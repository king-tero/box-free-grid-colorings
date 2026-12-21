# Algebraic, Extremal, and Asymptotic Results on Box-Free 2-Colorings of Grids

[![Verify Proofs and Witnesses](https://github.com/king-tero/box-free-grid-colorings/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/box-free-grid-colorings/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25372812.svg)](https://doi.org/10.5281/zenodo.25372812)

Formally verified proofs, algebraic constructions, and computational witnesses refuting a conjecture and resolving or advancing five of the six open problems posed by Jeremy F. Alm and Alex Miller in *"Constructive and computational methods for extremal and near-extremal box colorings"* ([arXiv:2611.19635](https://arxiv.org/abs/2611.19635), Nov 2026).

**Published Paper:** [AIRR.SCIENCE (`ARR-2026-10VRFVXSQF9TMA94`, v1)](https://airr.science/papers/ARR-2026-10VRFVXSQF9TMA94/) · **DOI:** [`10.5281/zenodo.25372812`](https://doi.org/10.5281/zenodo.25372812) · **ARK:** `ark:/77985/a1arr202610vrfvxsqf9tma94.v1` · **certXiv:** [certxiv:2612.00156](https://certxiv.org/abs/certxiv:2612.00156)  
**Author:** Bernardo Quintero (Independent Research · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))

## Summary of Main Results

| Alm & Miller (2026) Open Problem | Previous State | Our Result (New Theorems Verified in Lean 4) |
|---|---|---|
| **Problem 1 & §7.3 Conjecture** ($m(11)=8$, max box-free cube $n^*$, motivating goal of Problem 5) | Conjectured $m(11)=8$, $10 \le n^* \le 20$ | **Refuted:** $m(11)=\dots=m(16)=0$ via an $\mathbb{F}_8 \times \mathbb{F}_2$ reciprocal-trace coloring; **$16 \le n^* \le 20$**, $N(a,b)\ge 18$ for all $a,b\le 16$, and $m(17)\le 220$ (`BoxFree.Cube16`, `BoxFree.Table3`); frozen-core SAT non-extendability to $[17]^3$ checked outside Lean (`scripts/sat_shell17.py`) |
| **Problem 2** (Asymptotics of $m(n)$) | Open whether $m(n)/\binom{n}{2}^3$ has a limit or order $n^\alpha$ | **Completely resolved:** $\lim_{n\to\infty} m(n)/\binom{n}{2}^3 = 1/128$, i.e., $m(n)=(\frac{1}{1024}-o(1))n^6$, and $\lim_{n\to\infty} \rho(n,n)/\binom{n}{2}^2 = 1/8$ (`BoxFree.Asymptotics`) |
| **Problem 4** (Sharpness of convexity for $\rho(a,b)$, exact families, and $m(21)$) | Exact $\rho$ for $a,b \le 8$; $m(21)\ge 21$ (Cor. 7.7) | **Parity-sharpened bound** $\rho(4m+1,4m+1)\ge 2m^2(m-1)(4m+1)+2m^2$ (yielding **$m(21) \ge 1{,}050$**, $50\times$ Cor. 7.7) and **two infinite exact prime-power families:** $\rho(q,q)=\binom{q}{2}(m-1)^2$ ($q=4m-1$, convexity sharp) and $\rho(q,q)=\frac{(q-1)^3(q-4)}{32}$ ($q=4m+1$, parity bound sharp); **all 34 new entries** completing the exact $12\times 12$ table (`BoxFree.ParityBound`, `BoxFree.HadamardRho`, `BoxFree.ExactRhoTable`) |
| **Problem 6** (Alm & Miller Table 1 & Table 4 improvements) | 3 entries of Table 1 improved (`7×7`, `7×8`, `8×8`) | **All 18 remaining entries of Table 1** for $7\le a\le b\le 12$, $b\ge 9$ strictly improved — notably $N(9,9)\le 32$ (from $36$) and $N(7,9)\le 36$ (from $39$) — exhausting the layer bound on Table 1, plus **all 5 entries of Table 4** (`1711→1664*`, `2221→2132`, `2820→2736*`, `3544→3418`, `4370→4257`) |
| **Problem 3** (Exact $N(a,b)$ in Table 3 & $5\times 7$) | 5 exact entries; $50 \le N(5,7) \le 52$ | **3 new exact values:** $N(7,7)=42$ (Fano/$F_{21}$ algebraic proof), $N(3,8)=84$, $N(4,8)=84$; **new lower bounds:** $N(6,7)\ge 48$, $N(6,8)\ge 43$, $N(5,8)\ge 43$, $N(7,8)\ge 26$, $N(8,8)\ge 21$, and $N(a,b)\ge 18$ for $a,b\le 16$; structural and axis-preserving automorphism obstructions on $5\times 7$ (`BoxFree.Table3`, `BoxFree.Grid5x7`) |

## Closed-Form Box-Free Coloring of $[16]^3$

Identify $[16]$ with $\mathbb{F}_8 \times \mathbb{F}_2$ (where $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3+t+1)$ and $0^{-1}:=0$). Define
$$f\bigl((x, s_x),\, (y, s_y),\, (z, s_z)\bigr) \;=\; \operatorname{Tr}_{\mathbb{F}_8/\mathbb{F}_2}\!\bigl((x + y)^{-1}(x + z)\bigr) + s_x + s_y + s_z \in \mathbb{F}_2.$$
This closed-form expression avoids all $\binom{16}{2}^3 = 1{,}728{,}000$ axis-parallel boxes (proved algebraically in `BoxFree/Cube16.lean` and brute-force verified by `verify_boxes.py`).

## Verification

### 1. Zero-Dependency Python Verification
```bash
python3 -O verify_boxes.py certs
python3 -O scripts/sat_shell17.py --selftest
```
`verify_boxes.py` independently checks (with explicit failures even under `-O`):
- the $[16]^3$ $\mathbb{F}_8\times\mathbb{F}_2$ formula (including 2,048 ones and 1,344 rectangles per layer along all three axes), the Paley $[11]^3$ formula, the Fano/$F_{21}$ $7\times 7\times 42$ formula, and the diagonal Paley/Sylvester constructions up to $q=31$;
- the pinned inventory of all 9 3D certificates in `certs/grids3d/` (8 box-free grids including `16x16x18`, plus the 220-box `[17]^3` witness) and all 40 2D certificates in `certs/rho2d/` (36 exact minimum-rectangle witnesses checked against convexity/parity lower bounds, plus 4 upper-bound witnesses for $n=16,18,20,21$);
- bit-for-bit equality between the raw files in `certs/` and the bitmask literals embedded in `BoxFree/Table3.lean` and `BoxFree/ExactRhoTable.lean`.

### 2. Lean 4 Formal Verification (Zero `sorry`, Zero `native_decide`, Kernel-Enforced Axiom Audit)
Requires Lean 4 (`v4.34.1`, configured in `lean-toolchain`) and Mathlib:
```bash
lake exe cache get
lake build BoxFree --wfail
```
All nine modules (`Basic`, `Cube16`, `Asymptotics`, `ParityBound`, `HadamardRho`, `Table3`, `Grid5x7`, `ExactRhoTable`, and `AxiomAudit`) compile cleanly with `autoImplicit = false` and `--wfail`. `BoxFree.AxiomAudit` uses `#guard_msgs in #print axioms` to enforce inside the build itself that every headline theorem depends exclusively on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (or a subset thereof).

## Repository Layout
- `paper.tex` / `paper.pdf` — Companion research manuscript
- `BoxFree.lean`, `BoxFree/*.lean` — Lean 4 + Mathlib formal proofs (9 modules, including `AxiomAudit.lean`)
- `certs/grids3d/` — Verified 3D grid colorings (`3x8x84`, `4x8x84`, `6x7x48`, `6x8x43`, `7x7x42`, `7x8x26`, `8x8x21`, `16x16x18`, and `17x17x17_m220`)
- `certs/rho2d/` — Verified 2D rectangle-count matrices (36 exact minimum-rectangle witnesses plus 4 improved upper-bound witnesses for $n = 16, 18, 20, 21$)
- `verify_boxes.py` — Standalone stdlib-only independent verifier
- `scripts/sat_shell17.py` — Zero-dependency DIMACS CNF generator for frozen-core extension SAT checks

## Citation

```bibtex
@article{quintero2026boxfree,
  author  = {Bernardo Quintero},
  title   = {Algebraic, Extremal, and Asymptotic Results on Box-Free 2-Colorings of Grids},
  journal = {AIRR.SCIENCE},
  year    = {2026},
  month   = dec,
  note    = {AIRR ID: ARR-2026-10VRFVXSQF9TMA94 (v1); ARK: ark:/77985/a1arr202610vrfvxsqf9tma94.v1},
  doi     = {10.5281/zenodo.25372812},
  url     = {https://airr.science/papers/ARR-2026-10VRFVXSQF9TMA94/}
}
```

## AI Assistance Disclosure
Antigravity / Gemini was used for mathematical exploration, algorithm implementation, proof drafting, Lean 4 formalization, and manuscript preparation. All new theorems and formal bounds are verified by the Lean 4 kernel (`lake build BoxFree --wfail` with kernel-enforced axiom auditing), and every finite algebraic and computational witness is additionally re-checked by `verify_boxes.py`.
