#!/usr/bin/env python3
"""
Zero-dependency DIMACS CNF generator for frozen-core extension queries of the
F_8 x F_2 reciprocal-trace box-free coloring on [16]^3.

Usage:
  python3 scripts/sat_shell17.py --selftest
  python3 scripts/sat_shell17.py 17 17 17 > shell17.cnf
  python3 scripts/sat_shell17.py 16 17 17 > shell16x17x17.cnf
  python3 scripts/sat_shell17.py 16 16 19 > shell16x16x19.cnf

Any standard DIMACS SAT solver (e.g., CaDiCaL, Glucose, MiniSat, Kissat)
refutes 17 17 17, 16 17 17, and 16 16 19 in ~1 second (UNSAT), while
16 16 18 is satisfiable (witnessed by certs/grids3d/cert_16x16x18.txt).
"""

import os
import sys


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


def build_cube16() -> list[list[list[int]]]:
    inv = [0] * 8
    for u in range(1, 8):
        for v in range(1, 8):
            if gf8_mul(u, v) == 1:
                inv[u] = v
    tr = [u & 1 for u in range(8)]
    return [
        [
            [
                tr[gf8_mul(inv[(x & 7) ^ (y & 7)], (x & 7) ^ (z & 7))]
                ^ (x >> 3) ^ (y >> 3) ^ (z >> 3)
                for z in range(16)
            ]
            for y in range(16)
        ]
        for x in range(16)
    ]


def build_cnf(a: int, b: int, c: int, core_a: int = 16, core_b: int = 16, core_c: int = 16):
    """
    Build a DIMACS CNF (var_map, clauses) encoding box-free 2-colorings of
    [a] x [b] x [c] agreeing with the F_8 x F_2 coloring on [core_a] x [core_b] x [core_c].
    """
    cube = build_cube16()
    if not (0 <= core_a <= 16 and 0 <= core_b <= 16 and 0 <= core_c <= 16):
        raise ValueError("core dimensions must be <= 16")
    if not (a >= core_a and b >= core_b and c >= core_c):
        raise ValueError("grid dimensions must be >= core dimensions")

    fixed = {}
    var_map = {}
    next_var = 1
    for x in range(a):
        for y in range(b):
            for z in range(c):
                if x < core_a and y < core_b and z < core_c:
                    fixed[(x, y, z)] = cube[x][y][z]
                else:
                    var_map[(x, y, z)] = next_var
                    next_var += 1

    clauses: list[tuple[int, ...]] = []
    for x1 in range(a):
        for x2 in range(x1 + 1, a):
            for y1 in range(b):
                for y2 in range(y1 + 1, b):
                    for z1 in range(c):
                        for z2 in range(z1 + 1, c):
                            corners = (
                                (x1, y1, z1), (x1, y1, z2),
                                (x1, y2, z1), (x1, y2, z2),
                                (x2, y1, z1), (x2, y1, z2),
                                (x2, y2, z1), (x2, y2, z2),
                            )
                            has_f0 = False
                            has_f1 = False
                            free_vars = []
                            for pt in corners:
                                fv = fixed.get(pt)
                                if fv is None:
                                    free_vars.append(var_map[pt])
                                elif fv == 0:
                                    has_f0 = True
                                else:
                                    has_f1 = True
                            if has_f0 and has_f1:
                                continue
                            if not free_vars:
                                raise RuntimeError(f"Frozen core contains monochromatic box at {corners}")
                            # Forbid all-1 box if no corner is fixed to 0
                            if not has_f0:
                                clauses.append(tuple(-v for v in free_vars))
                            # Forbid all-0 box if no corner is fixed to 1
                            if not has_f1:
                                clauses.append(tuple(v for v in free_vars))
    return var_map, clauses


def check_assignment(var_map: dict, clauses: list[tuple[int, ...]], assignment: dict[int, int]) -> bool:
    for cl in clauses:
        sat = False
        for lit in cl:
            val = assignment[abs(lit)]
            if (lit > 0 and val == 1) or (lit < 0 and val == 0):
                sat = True
                break
        if not sat:
            return False
    return True


def selftest() -> None:
    # 1. Verify [15]^3 -> [16]^3 is satisfied by the true F_8 x F_2 coloring
    cube = build_cube16()
    vm16, cl16 = build_cnf(16, 16, 16, 15, 15, 15)
    assign16 = {v: cube[x][y][z] for (x, y, z), v in vm16.items()}
    if not check_assignment(vm16, cl16, assign16):
        raise RuntimeError("Selftest failed: true [16]^3 coloring violates [15]^3->[16]^3 CNF")

    # 2. Verify [16]^3 -> [16]x[16]x[18] is satisfied by certs/grids3d/cert_16x16x18.txt
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    cert18 = os.path.join(repo_root, "certs", "grids3d", "cert_16x16x18.txt")
    vm18, cl18 = build_cnf(16, 16, 18)
    lns = [l.strip() for l in open(cert18) if l.strip() and not l.strip().startswith("#")]
    assign18 = {}
    for (x, y, z), v in vm18.items():
        assign18[v] = int(lns[1 + z * 16 + x][y])
    if not check_assignment(vm18, cl18, assign18):
        raise RuntimeError("Selftest failed: cert_16x16x18.txt violates [16]^3->[16]x[16]x[18] CNF")

    # 3. Verify exact variable and clause counts for all reported extension queries
    expected = {
        (17, 17, 17): (817, 111616),
        (16, 17, 17): (528, 57344),
        (16, 16, 18): (512, 71808),
        (16, 16, 19): (768, 150912),
    }
    for (a, b, c), (ev, ec) in expected.items():
        vm, cl = build_cnf(a, b, c)
        if len(vm) != ev or len(cl) != ec:
            raise RuntimeError(f"Count mismatch for {a}x{b}x{c}: got ({len(vm)}, {len(cl)}), expected ({ev}, {ec})")
        print(f"[OK] CNF {a}x{b}x{c}: {len(vm)} vars, {len(cl)} clauses")
    print("[OK] Selftest passed: [15]^3->[16]^3 and cert_16x16x18.txt satisfy their CNFs.")


def main() -> None:
    if len(sys.argv) == 2 and sys.argv[1] == "--selftest":
        selftest()
        return
    if len(sys.argv) != 4:
        print("Usage: sat_shell17.py --selftest | sat_shell17.py <a> <b> <c>", file=sys.stderr)
        sys.exit(2)
    a, b, c = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    vm, clauses = build_cnf(a, b, c)
    print(f"p cnf {len(vm)} {len(clauses)}")
    for cl in clauses:
        print(" ".join(str(x) for x in cl) + " 0")


if __name__ == "__main__":
    main()
