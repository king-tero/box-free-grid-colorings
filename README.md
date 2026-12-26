# Algebraic, Extremal, and Asymptotic Results on Box-Free 2-Colorings of Grids

[![Verify Proofs and Witnesses](https://github.com/king-tero/box-free-grid-colorings/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/box-free-grid-colorings/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25372812.svg)](https://doi.org/10.5281/zenodo.25372812)

Formally verified proofs, algebraic constructions, and computational witnesses addressing the open problems of Jeremy F. Alm and Alex Miller in *"Constructive and computational methods for extremal and near-extremal box colorings"* ([arXiv:2611.19635](https://arxiv.org/abs/2611.19635), Nov 2026), with full priority attribution to concurrent November–December 2026 preprints and verified repositories by Vadim Genkin, Cameron Lyons, and FlareZ123.

**Author:** Bernardo Quintero (Independent Research · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))  
**DOI (v1):** [`10.5281/zenodo.25372812`](https://doi.org/10.5281/zenodo.25372812) · **certXiv:** [certxiv:2612.00156](https://certxiv.org/abs/certxiv:2612.00156) (`TCB-0`) · **Hexagon:** [2612.08334](https://hexagonmath.org/2612.08334)

## Priority & Concurrent Literature (Updated in v2)

Between Alm & Miller's preprint and our Version 1 (17 December 2026), Vadim Genkin posted three versions of *"Box-free colorings of three-dimensional grids: an 11-cube, a Fano construction and new values of $N(a,b)$"* on Zenodo ([v1, 20 Nov 2026](https://doi.org/10.5281/zenodo.24397815); [v2, 23 Nov 2026](https://doi.org/10.5281/zenodo.24457907); [v3, 7 Dec 2026](https://doi.org/10.5281/zenodo.24928303); concept record 24397814):

- **Genkin v1** first refuted $m(11)=8$ (via cyclotomic classes in $\mathbb{F}_{121}^*$), proved $N(7,7)=42$ by the Fano/$F_{21}$ construction, proved $N(3,b)=N(4,b)=L(3,b)$ for $8\le b\le 12$ (in particular $N(3,8)=N(4,8)=84$), obtained $N(6,7)\ge 50$, $N(7,8)\ge 28$, and $N(8,8)\ge 21$, and recorded in Table 2 the $16$ plain-convexity upper bounds matching $16$ of our $18$ improved Table 2 entries (all except $(7,9)$ and $(9,9)$).
- **Genkin v2** proved exact **$N(5,7)=52$** via an explicit order-$3$ coupled-symmetry construction.
- **Genkin v3** additionally verified and reported **$N(6,7)=52$** by C. Lyons ([`formal-math-lab`](https://github.com/Cameron-Lyons/formal-math-lab/tree/a20173b3a5/combinatorics/box-free), Lean 4) and **$N(5,8)=N(6,8)=46$, $N(7,8)\ge 30$, $N(8,8)\ge 30$** (as well as layer-bound failures at $(5,9)$ and $(3,17),(3,18)$) by FlareZ123 ([`sniper`](https://github.com/FlareZ123/sniper/tree/03e521a6c4/problems)), superseding all five computational lower bounds in our Table 4.

## Summary of Main Results

| Alm & Miller (2026) Open Problem | Our Result (All Verified in Lean 4 `TCB-0`) | Relation to Prior Work |
|---|---|---|
| **Problem 1 & §7.3 Conjecture** (max box-free cube $n^*$, $m(11)=8$, Problem 5) | Closed-form $\mathbb{F}_8 \times \mathbb{F}_2$ reciprocal-trace coloring (with $0^{-1}:=0$) proving **$m(11)=\dots=m(16)=0$** (**$16 \le n^* \le 20$**), Lean-verified core extensions to **$[16]\times[16]\times[18]$** ($N(a,b)\ge 18$ for all $a,b\le 16$) and **$m(17)\le 220$**, plus Paley $(11,5,2)$ biplane proof for $[11]^3$ (`BoxFree.Cube16`, `BoxFree.Table3`) | **New** for $[16]^3$, $[16]\times[16]\times[18]$, $m(17)\le 220$, and Paley $[11]^3$; Genkin v1 first refuted $m(11)=8$ via $\mathbb{F}_{121}^*$ |
| **Problem 2** (Asymptotics of $m(n)$) | **Exact limits:** $\lim_{n\to\infty} m(n)/\binom{n}{2}^3 = 1/128$ (i.e., $m(n)=(\frac{1}{1024}-o(1))n^6$) and $\lim_{n\to\infty} \rho(n,n)/\binom{n}{2}^2 = 1/8$ (`BoxFree.Asymptotics`) | **New** |
| **Problem 4** (Sharpness of convexity for $\rho(a,b)$, exact families, and $m(21)$) | **Parity-sharpened bound** $\rho(4m+1,4m+1)\ge 2m^2(m-1)(4m+1)+2m^2$ yielding **$m(21) \ge 1{,}050$** ($50\times$ Cor. 7.7), **$N(9,9)\le 32$**, **$N(7,9)\le 36$**, and **two infinite exact prime-power families** $\rho(q,q)$ for $q=4m-1$ and $q=4m+1$ (for any conference graph and any diagonal size $2m$ or $2m+1$); **all 34 new exact entries beyond `[AM2026, Table 2]`** completing the $12\times 12$ table of $\rho(a,b)$ (`BoxFree.ParityBound`, `BoxFree.HadamardRho`, `BoxFree.ExactRhoTable`) | **New** |
| **Problem 6** (Alm & Miller Table 1 & Table 4 improvements) | **All 18 entries of Alm & Miller Table 1** improvable by the layer bound across $3\le a\le b\le 12$ (our Table 2), plus **all 5 entries of Alm & Miller Table 4** (our Table 3: `1711→1664*`, `2221→2132`, `2820→2736*`, `3544→3418`, `4370→4257`) and $n=16$ | **New** for $(7,9)\le 36$, $(9,9)\le 32$, and all of Alm & Miller Table 4; the 16 plain-convexity bounds in our Table 2 match Genkin v1 Table 2 |
| **Problem 3** (Exact $N(a,b)$ in Table 3 & $5\times 7$) | Independent Lean-verified proofs of $N(7,7)=42$, $N(3,8)=N(4,8)=84$, lower bounds in Table 4, and **structural / axis-preserving $5$- and $7$-cycle obstructions on $5\times 7$** (`BoxFree.Table3`, `BoxFree.Grid5x7`) | Obstructions on $5\times 7$ are **new** (and compatible with Genkin v2's order-$3$ $[5]\times[7]\times[52]$ construction); exact/lower bounds on Table 4 were established earlier by Genkin v1–v3, Lyons, and FlareZ123 |

## Closed-Form Box-Free Coloring of $[16]^3$

Identify $[16]$ with $\mathbb{F}_8 \times \mathbb{F}_2$ (where $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3+t+1)$ and $0^{-1}:=0$). Define
$$f\bigl((x, s_x),\, (y, s_y),\, (z, s_z)\bigr) \;=\; \operatorname{Tr}_{\mathbb{F}_8/\mathbb{F}_2}\!\bigl((x + y)^{-1}(x + z)\bigr) + s_x + s_y + s_z \in \mathbb{F}_2.$$
This closed-form expression avoids all $\binom{16}{2}^3 = 1{,}728{,}000$ axis-parallel boxes (proved algebraically in `BoxFree/Cube16.lean` and brute-force verified by `verify_boxes.py`).

## Verification

### 1. Zero-Dependency Python Verification
```bash
python3 -BO verify_boxes.py certs
python3 -BO scripts/sat_shell17.py --selftest
```
`verify_boxes.py` independently checks finite instances and raw files (with explicit failures even under `-O`):
- finite algebraic instances: the $[16]^3$ $\mathbb{F}_8\times\mathbb{F}_2$ formula (including 2,048 ones and 1,344 rectangles per layer along all three axes), the Paley $[11]^3$ formula, the Fano/$F_{21}$ $7\times 7\times 42$ formula, the Sylvester $15\times 15$ design, and diagonal Paley prime-power instances up to $q=31$;
- the pinned inventory of all 9 3D certificates in `certs/grids3d/` (8 box-free grids including `16x16x18`, plus the 220-box `[17]^3` witness) and all 40 2D certificates in `certs/rho2d/` (36 exact minimum-rectangle witnesses checked against convexity/parity lower bounds, plus 4 upper-bound witnesses for $n=16,18,20,21$);
- **source-level bit-for-bit correspondence** between all 49 raw files in `certs/` (`9/9` 3D grids, `2/2` `[16]^3` frozen-core restrictions, and `40/40` 2D row-mask files) and Lean's embedded bitmasks and closed-form formulas (while the universal prime-power families and asymptotic density limits are proved inside the Lean 4 kernel).

### 2. Lean 4 Formal Verification (Zero `sorry`, Zero `native_decide`, Kernel Replay)
Requires Lean 4 (`v4.34.1`, configured in `lean-toolchain`) and Mathlib:
```bash
lake exe cache get
lake build BoxFree --wfail
lake env leanchecker --fresh BoxFree.AxiomAudit
```
All nine modules (`Basic`, `Cube16`, `Asymptotics`, `ParityBound`, `HadamardRho`, `Table3`, `Grid5x7`, `ExactRhoTable`, and `AxiomAudit`) compile with `autoImplicit = false` and `warningAsError = true`. `BoxFree.AxiomAudit` enforces `rfl` definitional unfolding checks, exact `@` type-signature guards (including the general parity bound, conference-graph theorem, and both universal prime-power families), 1-to-1 claim-mapping conjunction theorems, and `#guard_msgs in #print axioms` across every advertised theorem, table entry, and witness, confirming dependence exclusively on `[propext, Classical.choice, Quot.sound]`. Precisely two items in the paper lie outside the Lean formalization: (a) the three reported frozen-core SAT non-extendability observations of Remark 2.2 (CNF generator in `scripts/sat_shell17.py`) and (b) the 18 previously published entries of `[AM2026, Table 2]` ($3\le a\le b\le 8$, excluding $\rho(5,5)=2$, $\rho(5,7)=8$, and $\rho(7,7)=21$, which are formally proved in Lean).

## What Changed in Version 3
- Removed the redundant concept DOI from the `Genkin2026v3` citation (replacing it with plain-prose `concept record 24397814`) so every cited DOI/identifier has a direct prose citation.
- Aligned the verification-scope exception list identically across the Abstract, Section 7, and `README.md` (explicitly listing both the three frozen-core SAT observations of Remark 2.2 and the 18 previously published `[AM2026, Table 2]` entries outside Lean).
- Calibrated the Python verification wording in Section 7, AI Assistance Disclosure, and `README.md` to distinguish finite-instance and raw-file source correspondence checks in `verify_boxes.py` (up to $q=31$) from universal prime-power and asymptotic proofs in the Lean 4 kernel.
- Expanded `BoxFree.AxiomAudit` with exact `@` signature guards for `parity_sharpened_bound_int`, `rho_prime_pow_4m_sub_1`, `rho_prime_pow_4m_add_1`, `rectCount_conferenceMatrix_any`, and `rho_4m_add_1_eq_of_srg_any`, plus concise 1-to-1 claim-mapping conjunction theorems (`parity_bound_full`, `table3_all_bounds`, `grid5x7_all_obstructions`, and counterparts for all remaining multi-clause claims) audited by `#guard_msgs in #print axioms`.
- Defined the optimized ordinary convexity benchmark $C(a,b) = \max(C_{\mathrm{row}}(a,b), C_{\mathrm{col}}(a,b))$ explicitly in Section 5, qualified the 34 new pairs relative to `[AM2026, Table 2]`, and scrubbed stale priority/open-problem header comments across `BoxFree/*.lean`.

## What Changed in Version 2
- Added complete priority attribution and citations for Vadim Genkin (v1–v3, Zenodo `24397815` / `24457907` / `24928303`), Cameron Lyons (`formal-math-lab`), FlareZ123 (`sniper`), and incrediblecrab (`armchair-mathematics`), updating Table 2, Table 4, and Section 6.3 accordingly.
- Defined $N(a,b) \in \mathbb{N}\cup\{\infty\}$ rigorously in both `paper.tex` and Lean (`BoxFree.NGrid`, including `NGrid_eq_top_of_rho_eq_zero`, `NGrid_le_layer_bound`, and exact `NGrid` equalities).
- Fixed the conference-graph complement argument in Theorem 4.4 (parameter preservation via `srg_compl`, removing the unnecessary self-complementarity claim) and formalized both $|D|=2m$ and $|D|=2m+1$ in Lean (`rectCount_conferenceMatrix_any`).
- Formalized cell-by-cell frozen-core restriction theorems (`grid16x16x18_extends_cube16`, `grid17x17x17_extends_cube16`), closed 40/40 2D and 9/9 3D Lean↔certificate bit-identity, expanded `BoxFree.AxiomAudit` with `rfl` unfolds, `@` signature guards, and exhaustive `#print axioms` guards, and added `certxiv.json` plus `leanchecker --fresh` in CI.

## Repository Layout
- `paper.tex` / `paper.pdf` — Companion research manuscript
- `BoxFree.lean`, `BoxFree/*.lean` — Lean 4 + Mathlib formal proofs (9 modules, including `AxiomAudit.lean`)
- `certs/grids3d/` — 9 verified 3D grid colorings (`3x8x84`, `4x8x84`, `6x7x48`, `6x8x43`, `7x7x42`, `7x8x26`, `8x8x21`, `16x16x18`, and `17x17x17_m220`)
- `certs/rho2d/` — 40 verified 2D rectangle-count matrices (36 exact minimum-rectangle witnesses plus 4 improved upper-bound witnesses for $n = 16, 18, 20, 21$)
- `verify_boxes.py` — Standalone stdlib-only independent verifier
- `scripts/sat_shell17.py` — Zero-dependency DIMACS CNF generator for frozen-core extension SAT observations
- `certxiv.json` — Sandbox replay configuration for certXiv

## AI Assistance Disclosure
AI (Antigravity / Gemini) assisted with mathematical exploration, algorithm implementation, proof drafting, Lean 4 formalization, and manuscript preparation. Every theorem, universal prime-power family, asymptotic density limit, and embedded witness property proved in this paper (with the two exceptions noted above) is verified by the Lean 4 kernel (`lake build BoxFree --wfail` and `lake env leanchecker --fresh BoxFree.AxiomAudit`), while `verify_boxes.py` independently checks finite algebraic instances (up to $q=31$), all 49 raw certificate files, and source-level bit-for-bit correspondence with Lean's embedded masks and formulas.
