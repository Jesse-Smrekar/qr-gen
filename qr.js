// QR Code Generator - Vanilla JS, no external dependencies
// Supports Byte mode, EC Level L, Versions 1-10 (~271 char max)

const QRCode = (() => {
  // --- GF(256) Arithmetic (primitive polynomial 0x11D) ---
  const GF_EXP = new Array(256);
  const GF_LOG = new Array(256);

  (() => {
    let x = 1;
    for (let i = 0; i < 255; i++) {
      GF_EXP[i] = x;
      GF_LOG[x] = i;
      x <<= 1;
      if (x >= 256) x ^= 0x11D;
    }
    GF_EXP[255] = GF_EXP[0];
  })();

  function gfMul(a, b) {
    if (a === 0 || b === 0) return 0;
    return GF_EXP[(GF_LOG[a] + GF_LOG[b]) % 255];
  }

  function rsGenPoly(n) {
    let gen = [1];
    for (let i = 0; i < n; i++) {
      const result = new Array(gen.length + 1).fill(0);
      for (let j = 0; j < gen.length; j++) {
        result[j] ^= gen[j];
        result[j + 1] ^= gfMul(gen[j], GF_EXP[i]);
      }
      gen = result;
    }
    return gen;
  }

  function rsEncode(data, ecCount) {
    const gen = rsGenPoly(ecCount);
    const result = new Array(data.length + ecCount).fill(0);
    for (let i = 0; i < data.length; i++) result[i] = data[i];

    for (let i = 0; i < data.length; i++) {
      const coef = result[i];
      if (coef !== 0) {
        for (let j = 1; j < gen.length; j++) {
          result[i + j] ^= gfMul(gen[j], coef);
        }
      }
    }
    return result.slice(data.length);
  }

  // --- Version parameters (EC Level L) ---
  // [ecPerBlock, [[blockCount, dataCodewordsPerBlock], ...]]
  const VERSION_PARAMS = {
    1:  [7,  [[1, 19]]],
    2:  [10, [[1, 34]]],
    3:  [15, [[1, 55]]],
    4:  [20, [[1, 80]]],
    5:  [26, [[1, 108]]],
    6:  [18, [[2, 68]]],
    7:  [20, [[2, 78]]],
    8:  [24, [[2, 97]]],
    9:  [30, [[2, 116]]],
    10: [18, [[2, 68], [2, 69]]],
  };

  const ALIGNMENT_POSITIONS = {
    1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30],
    6: [6, 34], 7: [6, 22, 38], 8: [6, 24, 42], 9: [6, 26, 46], 10: [6, 28, 50],
  };

  const REMAINDER_BITS = { 1: 0, 2: 7, 3: 7, 4: 7, 5: 7, 6: 7, 7: 0, 8: 0, 9: 0, 10: 0 };

  function getVersion(dataLength) {
    for (let v = 1; v <= 10; v++) {
      const params = VERSION_PARAMS[v];
      let totalData = 0;
      for (const [count, dc] of params[1]) totalData += count * dc;
      const countBits = v <= 9 ? 8 : 16;
      if (4 + countBits + dataLength * 8 <= totalData * 8) return v;
    }
    return -1;
  }

  function encodeData(text, version) {
    const params = VERSION_PARAMS[version];
    let totalData = 0;
    for (const [count, dc] of params[1]) totalData += count * dc;

    const countBits = version <= 9 ? 8 : 16;
    const bytes = [];
    for (let i = 0; i < text.length; i++) bytes.push(text.charCodeAt(i) & 0xFF);

    const bits = [];
    // Mode indicator: 0100 (byte mode)
    bits.push(0, 1, 0, 0);
    // Character count
    for (let i = countBits - 1; i >= 0; i--) bits.push((bytes.length >> i) & 1);
    // Data bytes
    for (const b of bytes) for (let i = 7; i >= 0; i--) bits.push((b >> i) & 1);

    const totalBits = totalData * 8;
    // Terminator
    for (let i = 0; i < 4 && bits.length < totalBits; i++) bits.push(0);
    // Byte-align
    while (bits.length % 8 !== 0 && bits.length < totalBits) bits.push(0);
    // Pad bytes
    const padBytes = [0xEC, 0x11];
    let padIdx = 0;
    while (bits.length < totalBits) {
      const pb = padBytes[padIdx++ % 2];
      for (let i = 7; i >= 0; i--) bits.push((pb >> i) & 1);
    }

    const codewords = [];
    for (let i = 0; i < totalData; i++) {
      let val = 0;
      for (let j = 0; j < 8; j++) val = (val << 1) | (bits[i * 8 + j] || 0);
      codewords.push(val);
    }
    return codewords;
  }

  function computeECAndInterleave(codewords, version) {
    const [ecPerBlock, groups] = VERSION_PARAMS[version];
    const dataBlocks = [], ecBlocks = [];
    let offset = 0;

    for (const [count, dc] of groups) {
      for (let i = 0; i < count; i++) {
        const block = codewords.slice(offset, offset + dc);
        dataBlocks.push(block);
        ecBlocks.push(rsEncode(block, ecPerBlock));
        offset += dc;
      }
    }

    const result = [];
    const maxDataLen = Math.max(...dataBlocks.map(b => b.length));
    for (let i = 0; i < maxDataLen; i++)
      for (const block of dataBlocks) if (i < block.length) result.push(block[i]);
    for (let i = 0; i < ecPerBlock; i++)
      for (const block of ecBlocks) if (i < block.length) result.push(block[i]);

    return result;
  }

  // --- Matrix construction ---
  function createMatrix(version) {
    const size = version * 4 + 17;
    const matrix = Array.from({ length: size }, () => new Array(size).fill(null));
    const reserved = Array.from({ length: size }, () => new Array(size).fill(false));
    return { matrix, reserved, size };
  }

  function placeFinderPatterns({ matrix, reserved, size }) {
    function placeOne(row, col) {
      for (let r = -1; r <= 7; r++) {
        for (let c = -1; c <= 7; c++) {
          const mr = row + r, mc = col + c;
          if (mr < 0 || mr >= size || mc < 0 || mc >= size) continue;
          let dark;
          if (r === -1 || r === 7 || c === -1 || c === 7) dark = false;
          else if (r === 0 || r === 6 || c === 0 || c === 6) dark = true;
          else if (r >= 2 && r <= 4 && c >= 2 && c <= 4) dark = true;
          else dark = false;
          matrix[mr][mc] = dark;
          reserved[mr][mc] = true;
        }
      }
    }
    placeOne(0, 0);
    placeOne(0, size - 7);
    placeOne(size - 7, 0);
  }

  function placeTimingPatterns({ matrix, reserved, size }) {
    for (let i = 8; i < size - 8; i++) {
      const dark = i % 2 === 0;
      if (matrix[6][i] === null) { matrix[6][i] = dark; reserved[6][i] = true; }
      if (matrix[i][6] === null) { matrix[i][6] = dark; reserved[i][6] = true; }
    }
  }

  function placeAlignmentPatterns({ matrix, reserved, size }, version) {
    const positions = ALIGNMENT_POSITIONS[version];
    if (!positions.length) return;
    for (const row of positions) {
      for (const col of positions) {
        if (row <= 8 && col <= 8) continue;
        if (row <= 8 && col >= size - 8) continue;
        if (row >= size - 8 && col <= 8) continue;
        for (let r = -2; r <= 2; r++) {
          for (let c = -2; c <= 2; c++) {
            const dark = Math.abs(r) === 2 || Math.abs(c) === 2 || (r === 0 && c === 0);
            matrix[row + r][col + c] = dark;
            reserved[row + r][col + c] = true;
          }
        }
      }
    }
  }

  function reserveFormatInfo({ matrix, reserved, size }) {
    for (let i = 0; i <= 8; i++) {
      reserved[8][i] = true;
      reserved[i][8] = true;
    }
    for (let i = 0; i < 8; i++) reserved[8][size - 1 - i] = true;
    for (let i = 0; i < 7; i++) reserved[size - 1 - i][8] = true;
    matrix[size - 8][8] = true;
    reserved[size - 8][8] = true;
  }

  function reserveVersionInfo({ reserved, size }, version) {
    if (version < 7) return;
    for (let i = 0; i < 6; i++)
      for (let j = 0; j < 3; j++) {
        reserved[size - 11 + j][i] = true;
        reserved[i][size - 11 + j] = true;
      }
  }

  function placeData({ matrix, reserved, size }, bits) {
    let bitIdx = 0;
    let upward = true;
    for (let right = size - 1; right >= 1; right -= 2) {
      if (right === 6) right = 5;
      const rows = upward
        ? Array.from({ length: size }, (_, i) => size - 1 - i)
        : Array.from({ length: size }, (_, i) => i);
      for (const row of rows) {
        for (const col of [right, right - 1]) {
          if (col < 0 || col >= size || reserved[row][col]) continue;
          matrix[row][col] = bitIdx < bits.length ? bits[bitIdx] === 1 : false;
          bitIdx++;
        }
      }
      upward = !upward;
    }
  }

  // --- Masking ---
  const MASK_FNS = [
    (r, c) => (r + c) % 2 === 0,
    (r, c) => r % 2 === 0,
    (r, c) => c % 3 === 0,
    (r, c) => (r + c) % 3 === 0,
    (r, c) => (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0,
    (r, c) => ((r * c) % 2) + ((r * c) % 3) === 0,
    (r, c) => (((r * c) % 2) + ((r * c) % 3)) % 2 === 0,
    (r, c) => (((r + c) % 2) + ((r * c) % 3)) % 2 === 0,
  ];

  function applyMask(matrix, reserved, size, maskIdx) {
    const masked = matrix.map(row => [...row]);
    const fn = MASK_FNS[maskIdx];
    for (let r = 0; r < size; r++)
      for (let c = 0; c < size; c++)
        if (!reserved[r][c] && fn(r, c)) masked[r][c] = !masked[r][c];
    return masked;
  }

  function computePenalty(matrix, size) {
    let penalty = 0;

    // Rule 1: runs of 5+ same-color in rows/cols
    for (let r = 0; r < size; r++) {
      let count = 1;
      for (let c = 1; c < size; c++) {
        if (matrix[r][c] === matrix[r][c - 1]) count++;
        else { if (count >= 5) penalty += count - 2; count = 1; }
      }
      if (count >= 5) penalty += count - 2;
    }
    for (let c = 0; c < size; c++) {
      let count = 1;
      for (let r = 1; r < size; r++) {
        if (matrix[r][c] === matrix[r - 1][c]) count++;
        else { if (count >= 5) penalty += count - 2; count = 1; }
      }
      if (count >= 5) penalty += count - 2;
    }

    // Rule 2: 2x2 blocks
    for (let r = 0; r < size - 1; r++)
      for (let c = 0; c < size - 1; c++) {
        const v = matrix[r][c];
        if (v === matrix[r][c + 1] && v === matrix[r + 1][c] && v === matrix[r + 1][c + 1])
          penalty += 3;
      }

    // Rule 3: finder-like patterns
    const p1 = [true, false, true, true, true, false, true, false, false, false, false];
    const p2 = [false, false, false, false, true, false, true, true, true, false, true];
    for (let r = 0; r < size; r++) {
      for (let c = 0; c <= size - 11; c++) {
        let m1 = true, m2 = true;
        for (let i = 0; i < 11; i++) {
          if (matrix[r][c + i] !== p1[i]) m1 = false;
          if (matrix[r][c + i] !== p2[i]) m2 = false;
        }
        if (m1 || m2) penalty += 40;
      }
    }
    for (let c = 0; c < size; c++) {
      for (let r = 0; r <= size - 11; r++) {
        let m1 = true, m2 = true;
        for (let i = 0; i < 11; i++) {
          if (matrix[r + i][c] !== p1[i]) m1 = false;
          if (matrix[r + i][c] !== p2[i]) m2 = false;
        }
        if (m1 || m2) penalty += 40;
      }
    }

    // Rule 4: dark/light proportion
    let darkCount = 0;
    for (let r = 0; r < size; r++)
      for (let c = 0; c < size; c++) if (matrix[r][c]) darkCount++;
    const pct = (darkCount / (size * size)) * 100;
    const prev5 = Math.floor(pct / 5) * 5;
    penalty += Math.min(Math.abs(prev5 - 50) / 5, Math.abs(prev5 + 5 - 50) / 5) * 10;

    return penalty;
  }

  // --- Format & Version info ---
  function getFormatBits(maskIdx) {
    const data = (0b01 << 3) | maskIdx; // EC Level L = 01
    let bits = data << 10;
    let rem = bits;
    for (let i = 4; i >= 0; i--)
      if (rem & (1 << (i + 10))) rem ^= 0x537 << i;
    bits |= rem;
    return bits ^ 0x5412;
  }

  function placeFormatInfo(matrix, size, maskIdx) {
    const fmt = getFormatBits(maskIdx);
    const pos1 = [
      [8, 0], [8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 7], [8, 8],
      [7, 8], [5, 8], [4, 8], [3, 8], [2, 8], [1, 8], [0, 8],
    ];
    const pos2 = [
      [size - 1, 8], [size - 2, 8], [size - 3, 8], [size - 4, 8],
      [size - 5, 8], [size - 6, 8], [size - 7, 8],
      [8, size - 8], [8, size - 7], [8, size - 6], [8, size - 5],
      [8, size - 4], [8, size - 3], [8, size - 2], [8, size - 1],
    ];
    for (let i = 0; i < 15; i++) {
      const bit = ((fmt >> (14 - i)) & 1) === 1;
      matrix[pos1[i][0]][pos1[i][1]] = bit;
      matrix[pos2[i][0]][pos2[i][1]] = bit;
    }
  }

  function getVersionInfo(version) {
    let bits = version << 12;
    let rem = bits;
    for (let i = 5; i >= 0; i--)
      if (rem & (1 << (i + 12))) rem ^= 0x1F25 << i;
    return bits | rem;
  }

  function placeVersionInfo(matrix, size, version) {
    if (version < 7) return;
    const info = getVersionInfo(version);
    for (let i = 0; i < 18; i++) {
      const bit = ((info >> i) & 1) === 1;
      matrix[Math.floor(i / 3)][size - 11 + (i % 3)] = bit;
      matrix[size - 11 + (i % 3)][Math.floor(i / 3)] = bit;
    }
  }

  // --- Main API ---
  function generate(text) {
    const version = getVersion(text.length);
    if (version === -1) throw new Error("Input too long (max ~271 characters for QR version 10)");

    const size = version * 4 + 17;
    const dataCW = encodeData(text, version);
    const finalCW = computeECAndInterleave(dataCW, version);

    const bits = [];
    for (const cw of finalCW) for (let i = 7; i >= 0; i--) bits.push((cw >> i) & 1);
    for (let i = 0; i < (REMAINDER_BITS[version] || 0); i++) bits.push(0);

    const qr = createMatrix(version);
    placeFinderPatterns(qr);
    placeTimingPatterns(qr);
    placeAlignmentPatterns(qr, version);
    reserveFormatInfo(qr);
    reserveVersionInfo(qr, version);
    placeData(qr, bits);

    let bestMask = 0, bestPenalty = Infinity;
    for (let m = 0; m < 8; m++) {
      const masked = applyMask(qr.matrix, qr.reserved, size, m);
      placeFormatInfo(masked, size, m);
      placeVersionInfo(masked, size, version);
      const p = computePenalty(masked, size);
      if (p < bestPenalty) { bestPenalty = p; bestMask = m; }
    }

    const finalMatrix = applyMask(qr.matrix, qr.reserved, size, bestMask);
    placeFormatInfo(finalMatrix, size, bestMask);
    placeVersionInfo(finalMatrix, size, version);

    return { matrix: finalMatrix, size, version };
  }

  function renderToCanvas(canvas, qrData, moduleSize = 10, quietZone = 4) {
    const { matrix, size } = qrData;
    const total = (size + quietZone * 2) * moduleSize;
    canvas.width = total;
    canvas.height = total;
    const ctx = canvas.getContext("2d");

    ctx.fillStyle = "#FFFFFF";
    ctx.fillRect(0, 0, total, total);

    ctx.fillStyle = "#000000";
    for (let r = 0; r < size; r++)
      for (let c = 0; c < size; c++)
        if (matrix[r][c])
          ctx.fillRect((c + quietZone) * moduleSize, (r + quietZone) * moduleSize, moduleSize, moduleSize);
  }

  return { generate, renderToCanvas };
})();
