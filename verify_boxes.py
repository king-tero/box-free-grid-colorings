#!/usr/bin/env python3
"""
Standalone, stdlib-only independent verifier for all algebraic constructions,
3D grid witnesses, 2D rectangle-count witnesses, convexity/parity lower bounds,
and Lean-literal <-> certificate consistency in:
  "Algebraic, Extremal, and Asymptotic Results on Box-Free 2-Colorings of Grids"
  (companion to Alm & Miller, arXiv:2611.19635).

Zero external dependencies (Python 3.10+ standard library only).
All checks raise RuntimeError explicitly (safe even under `python3 -O`).
"""

import glob
import math
import os
import re
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


# Pinned inventory of 3D certificates: filename -> (a, b, c, expected_boxes)
EXPECTED_3D: dict[str, tuple[int, int, int, int]] = {
    "cert_3x8x84.txt": (3, 8, 84, 0),
    "cert_4x8x84.txt": (4, 8, 84, 0),
    "cert_6x7x48.txt": (6, 7, 48, 0),
    "cert_6x8x43.txt": (6, 8, 43, 0),
    "cert_7x7x42.txt": (7, 7, 42, 0),
    "cert_7x8x26.txt": (7, 8, 26, 0),
    "cert_8x8x21.txt": (8, 8, 21, 0),
    "cert_16x16x18.txt": (16, 16, 18, 0),
    "cert_17x17x17_m220.txt": (17, 17, 17, 220),
}

# Pinned inventory of 2D certificates: filename -> (a, b, expected_rects, is_exact)
EXPECTED_2D: dict[str, tuple[int, int, int, bool]] = {
    "rho_3x9.txt": (3, 9, 3, True),
    "rho_3x10.txt": (3, 10, 4, True),
    "rho_3x11.txt": (3, 11, 5, True),
    "rho_3x12.txt": (3, 12, 6, True),
    "rho_4x9.txt": (4, 9, 6, True),
    "rho_4x10.txt": (4, 10, 8, True),
    "rho_4x11.txt": (4, 11, 10, True),
    "rho_4x12.txt": (4, 12, 12, True),
    "rho_5x9.txt": (5, 9, 16, True),
    "rho_5x10.txt": (5, 10, 20, True),
    "rho_5x11.txt": (5, 11, 28, True),
    "rho_5x12.txt": (5, 12, 36, True),
    "rho_6x9.txt": (6, 9, 24, True),
    "rho_6x10.txt": (6, 10, 30, True),
    "rho_6x11.txt": (6, 11, 42, True),
    "rho_6x12.txt": (6, 12, 54, True),
    "rho_7x9.txt": (7, 9, 42, True),
    "rho_7x10.txt": (7, 10, 54, True),
    "rho_7x11.txt": (7, 11, 72, True),
    "rho_7x12.txt": (7, 12, 90, True),
    "rho_8x9.txt": (8, 9, 56, True),
    "rho_8x10.txt": (8, 10, 72, True),
    "rho_8x11.txt": (8, 11, 96, True),
    "rho_8x12.txt": (8, 12, 120, True),
    "rho_9x9.txt": (9, 9, 80, True),
    "rho_9x10.txt": (9, 10, 104, True),
    "rho_9x11.txt": (9, 11, 136, True),
    "rho_9x12.txt": (9, 12, 168, True),
    "rho_10x10.txt": (10, 10, 130, True),
    "rho_10x11.txt": (10, 11, 170, True),
    "rho_10x12.txt": (10, 12, 210, True),
    "rho_11x12.txt": (11, 12, 270, True),
    "rho_12x12.txt": (12, 12, 324, True),
    "rho_13x13.txt": (13, 13, 486, True),
    "rho_14x14.txt": (14, 14, 672, True),
    "rho_16x16.txt": (16, 16, 1250, False),
    "rho_17x17.txt": (17, 17, 1664, True),
    "rho_18x18.txt": (18, 18, 2132, False),
    "rho_20x20.txt": (20, 20, 3418, False),
    "rho_21x21.txt": (21, 21, 4257, False),
}


def plain_convex_lb(a: int, b: int) -> int:
    r0 = math.comb(b // 2, 2) + math.comb(b - b // 2, 2)
    s_min = a * r0
    m_slots = 2 * math.comb(b, 2)
    q, rem = divmod(s_min, m_slots)
    return rem * math.comb(q + 1, 2) + (m_slots - rem) * math.comb(q, 2)


def parity_lb_oriented(a: int, b: int) -> int:
    if a % 2 == 0 or b < 2:
        return 0
    r0 = math.comb(b // 2, 2) + math.comb(b - b // 2, 2)
    cb2 = math.comb(b, 2)
    best = 0
    for m in range(1, a + 2):
        rhs = 2 * m * (m - 1) * cb2 + (2 * m - 1) * (a * r0 - 2 * m * cb2) + r0
        lb = (rhs + 1) // 2
        if lb > best:
            best = lb
    return best


def best_rho_lb(a: int, b: int) -> int:
    return max(
        plain_convex_lb(a, b),
        plain_convex_lb(b, a),
        parity_lb_oriented(a, b),
        parity_lb_oriented(b, a),
    )


def count_rects_2d(mat: list[list[int]]) -> int:
    a, b = len(mat), len(mat[0])
    rects = 0
    for x1 in range(a):
        r1 = mat[x1]
        for x2 in range(x1 + 1, a):
            r2 = mat[x2]
            c0 = c1 = 0
            for y in range(b):
                if r1[y] == r2[y]:
                    if r1[y]:
                        c1 += 1
                    else:
                        c0 += 1
            rects += c1 * (c1 - 1) // 2 + c0 * (c0 - 1) // 2
    return rects


def verify_gf8_cube16() -> None:
    """Independently brute-force verify the F_8 x F_2 reciprocal-trace [16]^3 coloring."""
    def gf8_mul(u: int, v: int) -> int:
        r = 0
        for _ in range(3):
            if v & 1:
                r ^= u
            hi = u & 4
            u = (u << 1) & 7
            if hi:
                u ^= 3
            v >>= 1
        return r

    inv = [0] * 8
    for u in range(1, 8):
        for v in range(1, 8):
            if gf8_mul(u, v) == 1:
                inv[u] = v

    tr = [0] * 8
    for u in range(8):
        u2 = gf8_mul(u, u)
        u4 = gf8_mul(u2, u2)
        t = u ^ u2 ^ u4
        require(t in (0, 1) and t == (u & 1), f"Invalid GF(8) trace at {u}")
        tr[u] = t

    grid = [[[0] * 16 for _ in range(16)] for _ in range(16)]
    ones = 0
    for x in range(16):
        ux, sx = x & 7, x >> 3
        for y in range(16):
            uy, sy = y & 7, y >> 3
            d = inv[ux ^ uy]
            for z in range(16):
                uz, sz = z & 7, z >> 3
                val = tr[gf8_mul(d, ux ^ uz)] ^ sx ^ sy ^ sz
                grid[x][y][z] = val
                ones += val

    col_masks = [[sum(grid[x][y][z] << z for z in range(16)) for y in range(16)] for x in range(16)]
    full = (1 << 16) - 1
    total_rects = 0
    bad_boxes = 0
    for x1 in range(16):
        for x2 in range(x1 + 1, 16):
            for y1 in range(16):
                for y2 in range(y1 + 1, 16):
                    m1 = col_masks[x1][y1] & col_masks[x1][y2] & col_masks[x2][y1] & col_masks[x2][y2]
                    m0 = (full ^ col_masks[x1][y1]) & (full ^ col_masks[x1][y2]) & \
                         (full ^ col_masks[x2][y1]) & (full ^ col_masks[x2][y2])
                    k1 = m1.bit_count()
                    k0 = m0.bit_count()
                    total_rects += k1 + k0
                    bad_boxes += k1 * (k1 - 1) // 2 + k0 * (k0 - 1) // 2

    require(ones == 2048, f"Expected 2048 ones in [16]^3, got {ones}")
    require(bad_boxes == 0, f"FAIL [16]^3: bad_boxes={bad_boxes}")
    require(total_rects == 21504, f"Expected 21504 rectangles across 16 layers, got {total_rects}")

    # Verify every individual layer along ALL THREE axes has exactly 1344 rectangles
    for idx in range(16):
        rz = count_rects_2d([[grid[x][y][idx] for y in range(16)] for x in range(16)])
        rx = count_rects_2d([[grid[idx][y][z] for z in range(16)] for y in range(16)])
        ry = count_rects_2d([[grid[x][idx][z] for z in range(16)] for x in range(16)])
        require(rz == 1344 and rx == 1344 and ry == 1344,
                f"Layer {idx} rect counts mismatch: ({rx}, {ry}, {rz}) != (1344, 1344, 1344)")

    print(f"[OK] [16]^3 F_8 x F_2 reciprocal-trace coloring: 0/1,728,000 boxes, "
          f"ones={ones}/4096, 1344 rects/layer on all 3 axes, slots={total_rects}/28800 (74.7%)")


def verify_paley11_cube() -> None:
    """Independently brute-force verify the Paley (11, 5, 2) biplane [11]^3 coloring."""
    qr = {1, 3, 4, 5, 9}
    grid = [[[1 if (x + y + z) % 11 in qr else 0 for z in range(11)]
             for y in range(11)] for x in range(11)]
    bad = 0
    for x1 in range(11):
        for x2 in range(x1 + 1, 11):
            for y1 in range(11):
                for y2 in range(y1 + 1, 11):
                    c1 = c0 = 0
                    for z in range(11):
                        a, b, c, d = grid[x1][y1][z], grid[x1][y2][z], grid[x2][y1][z], grid[x2][y2][z]
                        if a == b == c == d:
                            if a:
                                c1 += 1
                            else:
                                c0 += 1
                    bad += c1 * (c1 - 1) // 2 + c0 * (c0 - 1) // 2
    require(bad == 0, f"FAIL Paley [11]^3: bad={bad}")
    print("[OK] [11]^3 Paley (11, 5, 2) biplane coloring: 0/166,375 boxes")


def verify_fano_7x7x42() -> None:
    """Independently verify the closed-form Fano / F_21 coloring of [7] x [7] x [42]."""
    qr7 = {1, 2, 4}
    muls = [1, 2, 4]
    slots: dict[tuple[int, int, int, int, int], int] = {}
    bad = 0
    for z in range(42):
        inv = z // 21
        a = muls[(z % 21) // 7]
        b = z % 7
        M = [[(1 if ((a * y + b - x) % 7) in qr7 else 0) ^ inv for y in range(7)] for x in range(7)]
        for x1 in range(7):
            for x2 in range(x1 + 1, 7):
                for y1 in range(7):
                    c0 = M[x1][y1]
                    if M[x2][y1] != c0:
                        continue
                    for y2 in range(y1 + 1, 7):
                        if M[x1][y2] == c0 and M[x2][y2] == c0:
                            key = (x1, x2, y1, y2, c0)
                            cnt = slots.get(key, 0)
                            bad += cnt
                            slots[key] = cnt + 1
    require(bad == 0 and len(slots) == 882, f"FAIL Fano 7x7x42: bad={bad}, slots={len(slots)}")
    print("[OK] [7]x[7]x[42] Fano/F_21 algebraic coloring: 0 boxes, 882/882 slots (100.0%)")


def verify_diagonal_algebraic_families() -> None:
    """Verify prime Paley constructions, prime-power F_9/F_25/F_27, and Sylvester 15x15."""
    # Prime Paley matrices
    primes_3mod4 = [(7, 21), (11, 220), (19, 2736), (23, 6325), (31, 22785)]
    for p, expected in primes_3mod4:
        qr = {(x * x) % p for x in range(1, p)}
        M = [[1 if (j - i) % p in qr else 0 for j in range(p)] for i in range(p)]
        r = count_rects_2d(M)
        lb = best_rho_lb(p, p)
        require(r == expected == lb, f"Paley {p}x{p} mismatch: r={r}, expected={expected}, lb={lb}")

    primes_1mod4 = [(5, 2), (13, 486), (17, 1664), (29, 17150)]
    for p, expected in primes_1mod4:
        qr = {(x * x) % p for x in range(1, p)}
        half = (p - 1) // 2
        M = [[(1 if i < half else 0) if i == j else (1 if (j - i) % p in qr else 0)
              for j in range(p)] for i in range(p)]
        r = count_rects_2d(M)
        lb = best_rho_lb(p, p)
        require(r == expected == lb, f"Paley conference {p}x{p} mismatch: r={r}, expected={expected}, lb={lb}")

    # Sylvester (15, 7, 3) Hadamard design
    M15 = [[1 if (((i + 1) & (j + 1)).bit_count() % 2 == 0) else 0 for j in range(15)] for i in range(15)]
    r15 = count_rects_2d(M15)
    require(r15 == 945 == best_rho_lb(15, 15), f"Sylvester 15x15 mismatch: {r15}")

    # Prime powers q = 9 (F_3[t]/(t^2+1)), q = 25 (F_5[t]/(t^2-2)), q = 27 (F_3[t]/(t^3-t+1))
    def check_fpk(p: int, irred: list[int], expected: int) -> None:
        d = len(irred) - 1
        elems: list[tuple[int, ...]] = [()]
        for _ in range(d):
            elems = [e + (c,) for e in elems for c in range(p)]
        q = len(elems)

        def sub(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
            return tuple((x - y) % p for x, y in zip(a, b))

        def mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
            res = [0] * (2 * d - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    res[i + j] = (res[i + j] + x * y) % p
            for i in range(2 * d - 2, d - 1, -1):
                c = res[i]
                if c:
                    for k in range(d):
                        res[i - d + k] = (res[i - d + k] - c * irred[k]) % p
                    res[i] = 0
            return tuple(res[:d])

        zero = (0,) * d
        sq = {mul(x, x) for x in elems if x != zero}
        require(len(sq) == (q - 1) // 2, f"Bad irreducible poly for GF({q})")
        if q % 4 == 3:
            M = [[1 if sub(elems[j], elems[i]) in sq else 0 for j in range(q)] for i in range(q)]
        else:
            half = (q - 1) // 2
            M = [[(1 if i < half else 0) if i == j else (1 if sub(elems[j], elems[i]) in sq else 0)
                  for j in range(q)] for i in range(q)]
        r = count_rects_2d(M)
        lb = best_rho_lb(q, q)
        require(r == expected == lb, f"GF({q}) Paley mismatch: r={r}, expected={expected}, lb={lb}")

    check_fpk(3, [1, 0, 1], 80)      # t^2 + 1 over F_3 -> GF(9)
    check_fpk(5, [3, 0, 1], 9072)    # t^2 + 3 (= t^2 - 2) over F_5 -> GF(25)
    check_fpk(3, [1, 2, 0, 1], 12636)  # t^3 + 2t + 1 over F_3 -> GF(27)
    print("[OK] Diagonal algebraic families verified (Paley q ∈ {5,7,9,11,13,17,19,23,25,27,29,31}, Sylvester 15)")


def load_3d_file(path: str) -> tuple[int, int, int, int, list[list[list[int]]]]:
    lns = [l.strip() for l in open(path) if l.strip() and not l.strip().startswith("#")]
    require(len(lns) >= 1, f"{path}: empty file")
    toks = lns[0].split()
    require(len(toks) >= 3, f"{path}: bad header {lns[0]!r}")
    a, b, c = int(toks[0]), int(toks[1]), int(toks[2])
    claimed = int(toks[3]) if len(toks) >= 4 else 0
    require(len(lns) == 1 + a * c, f"{path}: expected {1 + a * c} lines, got {len(lns)}")
    layers = []
    for z in range(c):
        M = []
        for x in range(a):
            row = lns[1 + z * a + x]
            require(len(row) == b and set(row) <= {"0", "1"}, f"{path}: bad row at z={z}, x={x}")
            M.append([1 if ch == "1" else 0 for ch in row])
        layers.append(M)
    return a, b, c, claimed, layers


def verify_3d_file(path: str, exp_a: int, exp_b: int, exp_c: int, exp_boxes: int) -> tuple[int, int, int, int, int]:
    a, b, c, claimed, layers = load_3d_file(path)
    require((a, b, c) == (exp_a, exp_b, exp_c),
            f"{path}: dimensions {(a, b, c)} != expected {(exp_a, exp_b, exp_c)}")
    require(claimed == exp_boxes,
            f"{path}: header claimed boxes {claimed} != expected {exp_boxes}")
    slots: dict[tuple[int, int, int, int, int], int] = {}
    boxes = 0
    for z in range(c):
        M = layers[z]
        for x1 in range(a):
            for x2 in range(x1 + 1, a):
                for y1 in range(b):
                    c0 = M[x1][y1]
                    if M[x2][y1] != c0:
                        continue
                    for y2 in range(y1 + 1, b):
                        if M[x1][y2] == c0 and M[x2][y2] == c0:
                            key = (x1, x2, y1, y2, c0)
                            cnt = slots.get(key, 0)
                            boxes += cnt
                            slots[key] = cnt + 1
    require(boxes == exp_boxes, f"{path}: actual boxes={boxes} != expected {exp_boxes}")
    return a, b, c, boxes, len(slots)


def load_2d_file(path: str) -> tuple[int, int, int, list[list[int]]]:
    lns = [l.strip() for l in open(path) if l.strip() and not l.strip().startswith("#")]
    require(len(lns) >= 1, f"{path}: empty file")
    toks = lns[0].split()
    require(len(toks) == 3, f"{path}: bad header {lns[0]!r}")
    a, b, claimed = int(toks[0]), int(toks[1]), int(toks[2])
    require(len(lns) == 1 + a, f"{path}: expected {1 + a} lines, got {len(lns)}")
    M = []
    for x in range(a):
        row = lns[1 + x]
        require(len(row) == b and set(row) <= {"0", "1"}, f"{path}: invalid row {x}")
        M.append([1 if ch == "1" else 0 for ch in row])
    return a, b, claimed, M


def verify_2d_file(path: str, exp_a: int, exp_b: int, exp_rects: int, is_exact: bool) -> int:
    a, b, claimed, M = load_2d_file(path)
    require((a, b) == (exp_a, exp_b), f"{path}: dims {(a, b)} != expected {(exp_a, exp_b)}")
    require(claimed == exp_rects, f"{path}: claimed {claimed} != expected {exp_rects}")
    rects = count_rects_2d(M)
    require(rects == exp_rects, f"{path}: actual rects={rects} != expected {exp_rects}")
    lb = best_rho_lb(a, b)
    if is_exact:
        require(rects == lb, f"{path}: exactness failed: rects={rects} != lower bound {lb}")
    else:
        require(rects >= lb, f"{path}: impossible rects={rects} < lower bound {lb}")
    return rects


def verify_lean_cert_consistency(repo_root: str, cert_root: str) -> None:
    """Verify bit-for-bit equality between Lean embedded witnesses and raw cert files."""
    table3_path = os.path.join(repo_root, "BoxFree", "Table3.lean")
    exact_path = os.path.join(repo_root, "BoxFree", "ExactRhoTable.lean")
    require(os.path.isfile(table3_path), f"Missing Lean file: {table3_path}")
    require(os.path.isfile(exact_path), f"Missing Lean file: {exact_path}")
    t3_src = open(table3_path).read()
    er_src = open(exact_path).read()

    # 1. Check all 8 bitmask-encoded 3D certificates in Table3.lean
    lean_3d_map = {
        "grid3x8x84Masks": "cert_3x8x84.txt",
        "grid4x8x84Masks": "cert_4x8x84.txt",
        "grid6x7x48Masks": "cert_6x7x48.txt",
        "grid6x8x43Masks": "cert_6x8x43.txt",
        "grid7x8x26Masks": "cert_7x8x26.txt",
        "grid8x8x21Masks": "cert_8x8x21.txt",
        "grid16x16x18Masks": "cert_16x16x18.txt",
        "grid17x17x17Masks": "cert_17x17x17_m220.txt",
    }
    for def_name, fname in lean_3d_map.items():
        cert_path = os.path.join(cert_root, "grids3d", fname)
        a, b, c, _, layers = load_3d_file(cert_path)
        expected_masks = [[sum(layers[z][x][y] << z for z in range(c)) for y in range(b)] for x in range(a)]
        # Locate definition body in Table3.lean
        m_start = re.search(rf"^(?:private\s+)?def {def_name}\b.*$", t3_src, re.M)
        require(m_start is not None, f"Could not find `def {def_name}` in Table3.lean")
        rest = t3_src[m_start.end():]
        m_end = re.search(r"^(theorem|def|lemma|private|end |/-!|/--)", rest, re.M)
        body = rest[:m_end.start()] if m_end else rest

        parsed: dict[tuple[int, int], int] = {}
        # Format A: | ⟨x, _⟩, ⟨y, _⟩ => val
        for mx, my, mv in re.findall(r"\|\s*⟨(\d+),\s*_⟩,\s*⟨(\d+),\s*_⟩\s*=>\s*(\d+)", body):
            parsed[(int(mx), int(my))] = int(mv)
        # Format B: | x => match y.1 with | 0 => v0 | 1 => v1 ... | _ => v_{b-1}
        if not parsed:
            row_lines = re.findall(r"^\s*\|\s*(\d+|_)\s*=>\s*match y\.1 with\s*(.+)$", body, re.M)
            for rx_idx, (rx_tok, rhs) in enumerate(row_lines):
                rx = a - 1 if rx_tok == "_" else int(rx_tok)
                require(rx == rx_idx, f"{def_name}: row index order mismatch at {rx_idx}")
                col_arms = re.findall(r"\|\s*(\d+|_)\s*=>\s*(\d+)", rhs)
                require(len(col_arms) == b, f"{def_name}: row {rx} has {len(col_arms)} != {b} arms")
                for ry_idx, (ry_tok, val_tok) in enumerate(col_arms):
                    ry = b - 1 if ry_tok == "_" else int(ry_tok)
                    require(ry == ry_idx, f"{def_name}: col index mismatch at ({rx}, {ry_idx})")
                    parsed[(rx, ry)] = int(val_tok)

        require(len(parsed) == a * b, f"{def_name}: parsed {len(parsed)} masks != {a * b}")
        for x in range(a):
            for y in range(b):
                require(parsed[(x, y)] == expected_masks[x][y],
                        f"{def_name} vs {fname}: mismatch at ({x}, {y}): {parsed[(x, y)]} != {expected_masks[x][y]}")

    # 1b. Check cert_7x7x42.txt bit-for-bit against the algebraic fano42Coloring formula
    a7, b7, c7, _, layers7 = load_3d_file(os.path.join(cert_root, "grids3d", "cert_7x7x42.txt"))
    require((a7, b7, c7) == (7, 7, 42), "cert_7x7x42.txt dimensions mismatch")
    qr7 = {1, 2, 4}
    muls7 = [1, 2, 4]
    for z in range(42):
        inv = z // 21
        am = muls7[(z % 21) // 7]
        bm = z % 7
        for x in range(7):
            for y in range(7):
                expected = (1 if ((am * y + bm - x) % 7) in qr7 else 0) ^ inv
                require(layers7[z][x][y] == expected,
                        f"cert_7x7x42.txt vs fano42Coloring mismatch at ({x}, {y}, {z})")

    # 1c. Check cert_16x16x18.txt and cert_17x17x17_m220.txt restrict identically to cube16 on [16]^3
    def gf8_mul(u: int, v: int) -> int:
        r = 0
        for _ in range(3):
            if v & 1:
                r ^= u
            hi = u & 4
            u = (u << 1) & 7
            if hi:
                u ^= 3
            v >>= 1
        return r

    inv8 = [0] * 8
    for u in range(1, 8):
        for v in range(1, 8):
            if gf8_mul(u, v) == 1:
                inv8[u] = v
    cube16 = [
        [
            [
                (gf8_mul(inv8[(x & 7) ^ (y & 7)], (x & 7) ^ (z & 7)) & 1)
                ^ (x >> 3) ^ (y >> 3) ^ (z >> 3)
                for z in range(16)
            ]
            for y in range(16)
        ]
        for x in range(16)
    ]
    for ext_fname in ("cert_16x16x18.txt", "cert_17x17x17_m220.txt"):
        _, _, _, _, ext_layers = load_3d_file(os.path.join(cert_root, "grids3d", ext_fname))
        for x in range(16):
            for y in range(16):
                for z in range(16):
                    require(ext_layers[z][x][y] == cube16[x][y][z],
                            f"{ext_fname} differs from cube16Coloring at ({x}, {y}, {z})")

    # 2. Check all 40 row-mask 2D witnesses in ExactRhoTable.lean (zero exclusions)
    checked_2d = 0
    for fname, (exp_a, exp_b, _, _) in sorted(EXPECTED_2D.items()):
        def_name = f"rhoRows_{exp_a}_{exp_b}"
        cert_path = os.path.join(cert_root, "rho2d", fname)
        a, b, _, M = load_2d_file(cert_path)
        expected_rows = [sum(M[x][y] << y for y in range(b)) for x in range(a)]
        m_start = re.search(rf"^private def {def_name}\b.*$", er_src, re.M)
        require(m_start is not None, f"Could not find `private def {def_name}` in ExactRhoTable.lean")
        rest = er_src[m_start.end():]
        m_end = re.search(r"^(theorem|def|lemma|private|end |/-!|/--)", rest, re.M)
        body = rest[:m_end.start()] if m_end else rest
        arms = re.findall(r"\|\s*(?:⟨(\d+),\s*_⟩|(\d+|_))\s*=>\s*(\d+)", body)
        require(len(arms) == a, f"{def_name}: parsed {len(arms)} rows != {a}")
        for x_idx, (fin_tok, nat_tok, val_tok) in enumerate(arms):
            x_tok = fin_tok or nat_tok
            rx = a - 1 if x_tok == "_" else int(x_tok)
            require(rx == x_idx, f"{def_name}: row index mismatch at {x_idx}")
            require(int(val_tok) == expected_rows[x_idx],
                    f"{def_name} vs {fname}: row {x_idx} mismatch: {val_tok} != {expected_rows[x_idx]}")
        checked_2d += 1

    print(f"[OK] Lean <-> certs bit-identity verified: {len(lean_3d_map) + 1}/9 3D grids (8 masks + fano42), "
          f"2/2 [16]^3 frozen-core restrictions, and {checked_2d}/40 2D row-masks identical")


def main() -> None:
    repo_root = os.path.dirname(os.path.abspath(__file__))
    cert_root = sys.argv[1] if len(sys.argv) > 1 else os.path.join(repo_root, "certs")

    verify_gf8_cube16()
    verify_paley11_cube()
    verify_fano_7x7x42()
    verify_diagonal_algebraic_families()

    g3_dir = os.path.join(cert_root, "grids3d")
    require(os.path.isdir(g3_dir), f"Missing required 3D certificate directory: {g3_dir}")
    actual_3d = {os.path.basename(p) for p in glob.glob(os.path.join(g3_dir, "*.txt"))}
    require(actual_3d == set(EXPECTED_3D.keys()),
            f"3D certificate inventory mismatch:\n  missing={sorted(set(EXPECTED_3D) - actual_3d)}\n  extra={sorted(actual_3d - set(EXPECTED_3D))}")
    for fname in sorted(EXPECTED_3D):
        exp_a, exp_b, exp_c, exp_boxes = EXPECTED_3D[fname]
        a, b, c, boxes, used = verify_3d_file(os.path.join(g3_dir, fname), exp_a, exp_b, exp_c, exp_boxes)
        tot = 2 * math.comb(a, 2) * math.comb(b, 2)
        print(f"[OK] 3D {fname:24s}: {a}x{b}x{c} boxes={boxes:<3d} slots={used}/{tot} ({100*used/tot:.1f}%)")

    r2_dir = os.path.join(cert_root, "rho2d")
    require(os.path.isdir(r2_dir), f"Missing required 2D certificate directory: {r2_dir}")
    actual_2d = {os.path.basename(p) for p in glob.glob(os.path.join(r2_dir, "*.txt"))}
    require(actual_2d == set(EXPECTED_2D.keys()),
            f"2D certificate inventory mismatch:\n  missing={sorted(set(EXPECTED_2D) - actual_2d)}\n  extra={sorted(actual_2d - set(EXPECTED_2D))}")
    for fname in sorted(EXPECTED_2D):
        exp_a, exp_b, exp_rects, is_exact = EXPECTED_2D[fname]
        verify_2d_file(os.path.join(r2_dir, fname), exp_a, exp_b, exp_rects, is_exact)
    print(f"[OK] 2D rho certificates: all {len(EXPECTED_2D)} pinned matrices verified (exact LB match on all 36 exact entries)")

    verify_lean_cert_consistency(repo_root, cert_root)
    print("\nALL CHECKS PASSED WITH 0 ERRORS.")


if __name__ == "__main__":
    main()
