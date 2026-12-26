import BoxFree.ParityBound
import Mathlib.GroupTheory.Perm.Basic

/-!
# Structural Classification of `5 × 7` Layers (Alm & Miller Problem 3)

For the `5 × 7` grid (`ρ(5, 7) = 8`, 420 colored rectangle slots; Alm & Miller established
`50 ≤ N(5, 7) ≤ 52`, and Genkin 2026, v2 subsequently proved `N(5, 7) = 52`),
we prove:
1. **Column-Weight Dichotomy**: Every `5 × 7` 2-coloring with `rectCount f ≤ 9` has
   every column of weight `2` or `3`.
2. **Odd Color Split of Minimal Layers**: Every minimal `5 × 7` layer (`rectCount f = 8`)
   satisfies `redRectCount f = 2 * b - 3` (where `b` is the number of weight-3 columns),
   forcing `2 ≤ b ≤ 5` and `(redRectCount, blueRectCount) ∈ {(1, 7), (3, 5), (5, 3), (7, 1)}`.
3. **Symmetry Obstruction (Order-5 and Order-7 Automorphisms)**:
   - Any `5 × 7` layer fixed by a 5-cycle on rows (with constant columns) has `rectCount ≥ 90`.
   - Any `5 × 7` layer fixed by a 7-cycle on columns (with constant rows) has `rectCount ≥ 84`.
   - Consequently, in any box-free `5 × 7 × c` coloring with `c ≥ 44`, no layer can be
     row-constant or column-constant, ruling out any prime-order `p ∈ {5, 7}` layer-permuting
     automorphism whenever `p ∤ c` (in particular for `c ∈ {51, 52}`).
-/

namespace BoxFree

/-- Exact lower bound `ρ(5, 7) ≥ 8`. -/
theorem rho_5_7_ge : 8 ≤ rho 5 7 := by
  rw [rho_comm]
  refine le_rho (fun f => ?_)
  have h := plain_convex_bound_int f 1
  norm_num [Nat.choose] at h; omega

/-- Number of `col`-colored monochromatic rectangles in a 2D coloring. -/
def colorRectCount {a b : ℕ} (f : Coloring2D a b) (col : Bool) : ℕ :=
  ∑ p ∈ orderedPairs a, (kCol (transpose2D f) col p.1 p.2).choose 2

/-- Bridge linking `colorRectCount` directly to the canonical `IsMonoRect` definition in `Basic.lean`. -/
theorem colorRectCount_eq_card_monoRect {a b : ℕ} (f : Coloring2D a b) (col : Bool) :
    colorRectCount f col =
    ((orderedPairs a ×ˢ orderedPairs b).filter
      (fun q => IsMonoRect f q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 = col)).card := by
  unfold colorRectCount
  have hcard : ((orderedPairs a ×ˢ orderedPairs b).filter
      (fun q => IsMonoRect f q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 = col)).card =
      ∑ p ∈ orderedPairs a, ((orderedPairs b).filter
        (fun r => IsMonoRect f p.1 p.2 r.1 r.2 ∧ f p.1 r.1 = col)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_product]
  rw [hcard]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  let S : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => f p.1 j = col ∧ f p.2 j = col)
  change S.card.choose 2 = _
  rw [← Finset.card_powersetCard 2 S]
  symm
  refine Finset.card_bij (fun r _ => {r.1, r.2}) ?_ ?_ ?_
  · intro r hr
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hr.1)⟩
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hr.2 with ⟨⟨_, _, h12, h21, h22⟩, h11⟩
    rcases hj with rfl | rfl
    · simp [S, h11, h21]
    · simp [S, h12, h22, h11]
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have h1m : r₁.1 ∈ ({r₂.1, r₂.2} : Finset (Fin b)) := by rw [← heq]; simp
    have h2m : r₁.2 ∈ ({r₂.1, r₂.2} : Finset (Fin b)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
    ext <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨j₁, j₂, hjne, rfl⟩
    have h1 : f p.1 j₁ = col ∧ f p.2 j₁ = col := by simpa [S] using hs.1 (by simp)
    have h2 : f p.1 j₂ = col ∧ f p.2 j₂ = col := by simpa [S] using hs.1 (by simp)
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · refine ⟨(j₁, j₂), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨by simp [orderedPairs, hlt],
        ⟨hp, hlt, by rw [h2.1, h1.1], by rw [h1.2, h1.1], by rw [h2.2, h1.1]⟩, h1.1⟩
    · refine ⟨(j₂, j₁), ?_, Finset.pair_comm j₂ j₁⟩
      rw [Finset.mem_filter]
      exact ⟨by simp [orderedPairs, hgt],
        ⟨hp, hgt, by rw [h1.1, h2.1], by rw [h2.2, h2.1], by rw [h1.2, h2.1]⟩, h2.1⟩

lemma rectCount_eq_red_add_blue {a b : ℕ} (f : Coloring2D a b) :
    rectCount f = colorRectCount f true + colorRectCount f false := by
  rw [← rectCount_transpose f, rectCount_eq_sum_kCol_choose, Finset.sum_add_distrib]
  rfl

/-- Concrete minimal `5 × 7` coloring attaining `rectCount = 8` (proving `ρ(5, 7) = 8` and
non-vacuity of the minimal-layer classification `grid5x7_minimal_color_split`). -/
def grid5x7Min : Coloring2D 5 7 := fun i j =>
  let rowMask : ℕ := match i.1 with
    | 0 => 45
    | 1 => 50
    | 2 => 25
    | 3 => 78
    | _ => 116
  rowMask.testBit j.1

theorem grid5x7Min_rectCount : rectCount grid5x7Min = 8 := by decide

theorem rho_5_7_eq : rho 5 7 = 8 :=
  le_antisymm (le_trans (rho_le grid5x7Min) (le_of_eq grid5x7Min_rectCount)) rho_5_7_ge

theorem N_5_7_le_52 {c : ℕ} (f : Coloring3D 5 7 c) (hf : IsBoxFree f) : c ≤ 52 := by
  have hb := layer_bound_of_isBoxFree f hf
  have hr := rho_5_7_ge
  have h1 : 2 * (5 : ℕ).choose 2 * (7 : ℕ).choose 2 = 420 := by decide
  rw [h1] at hb
  have h2 : c * 8 ≤ c * rho 5 7 := Nat.mul_le_mul_left c hr
  omega

theorem NGrid_5_7_le_52 : NGrid 5 7 ≤ 52 :=
  NGrid_le_of_all_le (fun f hf => N_5_7_le_52 f hf)

/-- **Theorem 1 (Column-Weight Dichotomy)**:
Every `5 × 7` coloring with `rectCount f ≤ 9` has every column of weight `2` or `3`. -/
theorem grid5x7_colWt_two_or_three (f : Coloring2D 5 7) (hf : rectCount f ≤ 9)
    (j₀ : Fin 7) : colWt f j₀ = 2 ∨ colWt f j₀ = 3 := by
  by_contra hbad
  have hw_le : colWt f j₀ ≤ 5 := by
    calc colWt f j₀ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp
  -- In transpose2D f : Coloring2D 7 5, rowWt (transpose2D f) j = colWt f j!
  have hrow_eq : ∀ j : Fin 7, rowWt (transpose2D f) j = colWt f j := fun j => rfl
  -- Column j₀ has weight ∈ {0, 1, 4, 5}, contributing ≥ 6; every other column contributes ≥ 4!
  have hbad_ge : 6 ≤ (colWt f j₀).choose 2 + (5 - colWt f j₀).choose 2 := by
    have : colWt f j₀ = 0 ∨ colWt f j₀ = 1 ∨ colWt f j₀ = 4 ∨ colWt f j₀ = 5 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hall_ge : ∀ j : Fin 7, 4 ≤ (colWt f j).choose 2 + (5 - colWt f j).choose 2 := by
    intro j
    have hj : colWt f j ≤ 5 := by
      calc colWt f j ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
        _ = 5 := by simp
    have h := choose_two_add_sub_ge 5 (colWt f j) hj
    norm_num [Nat.choose] at h; exact h
  have hS_ge : 30 ≤ ∑ p ∈ orderedPairs 5,
      (kCol (transpose2D f) true p.1 p.2 + kCol (transpose2D f) false p.1 p.2) := by
    rw [sum_kCol_eq_sum_rowWt]
    simp_rw [hrow_eq]
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 7)))
      (f := fun j => (colWt f j).choose 2 + (5 - colWt f j).choose 2) (Finset.mem_univ j₀)
    have herase : 6 * 4 ≤ ∑ j ∈ Finset.univ.erase j₀,
        ((colWt f j).choose 2 + (5 - colWt f j).choose 2) := by
      calc 6 * 4 = ∑ _j ∈ Finset.univ.erase j₀, 4 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]; rfl
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hall_ge j)
    omega
  -- By k.choose 2 ≥ k - 1 on all 20 counts (10 red + 10 blue): rectCount f ≥ 30 - 20 = 10!
  have hrect_ge : 10 ≤ rectCount f := by
    rw [← rectCount_transpose f, rectCount_eq_sum_kCol_choose]
    have hsum : ∑ p ∈ orderedPairs 5,
        (kCol (transpose2D f) true p.1 p.2 + kCol (transpose2D f) false p.1 p.2) ≤
        ∑ p ∈ orderedPairs 5,
        (((kCol (transpose2D f) true p.1 p.2).choose 2 + 1) +
         ((kCol (transpose2D f) false p.1 p.2).choose 2 + 1)) :=
      Finset.sum_le_sum (fun p _ => add_le_add (le_choose_two_add_one _) (le_choose_two_add_one _))
    have hconst : ∑ p ∈ orderedPairs 5,
        (((kCol (transpose2D f) true p.1 p.2).choose 2 + 1) +
         ((kCol (transpose2D f) false p.1 p.2).choose 2 + 1)) =
        (∑ p ∈ orderedPairs 5,
          ((kCol (transpose2D f) true p.1 p.2).choose 2 +
           (kCol (transpose2D f) false p.1 p.2).choose 2)) + 20 := by
      have hre : ∀ p ∈ orderedPairs 5,
          ((kCol (transpose2D f) true p.1 p.2).choose 2 + 1) +
          ((kCol (transpose2D f) false p.1 p.2).choose 2 + 1) =
          ((kCol (transpose2D f) true p.1 p.2).choose 2 +
           (kCol (transpose2D f) false p.1 p.2).choose 2) + 2 := fun _ _ => by omega
      rw [Finset.sum_congr rfl hre, Finset.sum_add_distrib, Finset.sum_const,
          card_orderedPairs, smul_eq_mul]
      norm_num [Nat.choose]
    omega
  omega

/-- Helper: sum of `kCol (transpose2D f) col` over row-pairs equals column-wise sum of `C(wt, 2)`. -/
private lemma sum_kCol_single_color {a b : ℕ} (f : Coloring2D a b) (col : Bool) :
    ∑ p ∈ orderedPairs a, kCol (transpose2D f) col p.1 p.2 =
    ∑ j : Fin b, ((Finset.univ.filter (fun i : Fin a => f i j = col)).card).choose 2 := by
  have h1 : ∀ j : Fin b,
      ((Finset.univ.filter (fun i : Fin a => f i j = col)).card).choose 2 =
      ((orderedPairs a).filter (fun p => f p.1 j = col ∧ f p.2 j = col)).card := by
    intro j
    let T : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => f i j = col)
    change T.card.choose 2 = _
    rw [← Finset.card_powersetCard 2 T]
    symm
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp.1)⟩
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [T, hp.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin a)) := by rw [← heq]; simp
      have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin a)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m; ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
      have hu : f u j = col := by simpa [T] using hs.1 (by simp)
      have hv : f v j = col := by simpa [T] using hs.1 (by simp)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩; simp [orderedPairs, hlt, hu, hv]
      · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩; simp [orderedPairs, hgt, hu, hv]
  simp_rw [h1]
  trans (∑ p ∈ orderedPairs a, ∑ j : Fin b, if f p.1 j = col ∧ f p.2 j = col then (1 : ℕ) else 0)
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    unfold kCol transpose2D; rw [Finset.card_filter]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.card_filter]

/-- **Theorem 2 (Odd Color Split of Every Minimal `5 × 7` Layer)**:
If `rectCount f = 8`, and `b` is the number of weight-3 columns of `f`, then
`2 ≤ b ≤ 5`, `colorRectCount f true = 2 * b - 3`, `colorRectCount f false = 11 - 2 * b`,
and hence both `colorRectCount f true` and `colorRectCount f false` are ODD! -/
theorem grid5x7_minimal_color_split (f : Coloring2D 5 7) (hf : rectCount f = 8) :
    let b := (Finset.univ.filter (fun j : Fin 7 => colWt f j = 3)).card
    2 ≤ b ∧ b ≤ 5 ∧
    colorRectCount f true = 2 * b - 3 ∧
    colorRectCount f false = 11 - 2 * b ∧
    colorRectCount f true % 2 = 1 := by
  intro b
  have hwt : ∀ j : Fin 7, colWt f j = 2 ∨ colWt f j = 3 :=
    grid5x7_colWt_two_or_three f (by omega)
  -- Compute S_true = 7 + 2 * b and S_false = 21 - 2 * b
  have hS_true : ∑ p ∈ orderedPairs 5, kCol (transpose2D f) true p.1 p.2 = 7 + 2 * b := by
    rw [sum_kCol_single_color]
    have hterm : ∀ j : Fin 7,
        ((Finset.univ.filter (fun i : Fin 5 => f i j = true)).card).choose 2 =
        1 + if colWt f j = 3 then 2 else 0 := by
      intro j
      change (colWt f j).choose 2 = _
      rcases hwt j with h | h <;> rw [h] <;> decide
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    change 7 + b * 2 = 7 + 2 * b; ring
  have hS_false : ∑ p ∈ orderedPairs 5, kCol (transpose2D f) false p.1 p.2 = 21 - 2 * b := by
    rw [sum_kCol_single_color]
    have hb_le : b ≤ 7 := by
      calc b ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_filter_le _ _
        _ = 7 := by simp
    have hterm : ∀ j : Fin 7,
        ((Finset.univ.filter (fun i : Fin 5 => f i j = false)).card).choose 2 =
        if colWt f j = 3 then 1 else 3 := by
      intro j
      have hcomp : (Finset.univ.filter (fun i : Fin 5 => f i j = false)).card = 5 - colWt f j := by
        unfold colWt
        have htot : (Finset.univ.filter (fun i : Fin 5 => f i j = true)).card +
                    (Finset.univ.filter (fun i : Fin 5 => f i j = false)).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : Finset.univ.filter (fun i : Fin 5 => f i j = true) ∪
                   Finset.univ.filter (fun i : Fin 5 => f i j = false) = Finset.univ := by
              ext i; cases f i j <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
        omega
      rw [hcomp]
      rcases hwt j with h | h <;> rw [h] <;> decide
    have hterm2 : ∀ j : Fin 7,
        (if colWt f j = 3 then 1 else 3) + (if colWt f j = 3 then 2 else 0) = 3 := by
      intro j; split_ifs <;> rfl
    have hsum_add : (∑ j : Fin 7, if colWt f j = 3 then 1 else 3) +
                    (∑ j : Fin 7, if colWt f j = 3 then 2 else 0) = 21 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => hterm2 j),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]; decide
    have hb2 : (∑ j : Fin 7, if colWt f j = 3 then 2 else 0) = 2 * b := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; change b * 2 = 2 * b; ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]; omega
  -- For EVERY color, S_col ≤ colorRectCount f col + 10 (from k ≤ k.choose 2 + 1 on 10 pairs)!
  have hcol_lb : ∀ col : Bool,
      ∑ p ∈ orderedPairs 5, kCol (transpose2D f) col p.1 p.2 ≤ colorRectCount f col + 10 := by
    intro col
    unfold colorRectCount
    calc ∑ p ∈ orderedPairs 5, kCol (transpose2D f) col p.1 p.2
        ≤ ∑ p ∈ orderedPairs 5, ((kCol (transpose2D f) col p.1 p.2).choose 2 + 1) :=
          Finset.sum_le_sum (fun p _ => le_choose_two_add_one _)
      _ = (∑ p ∈ orderedPairs 5, (kCol (transpose2D f) col p.1 p.2).choose 2) + 10 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_orderedPairs, smul_eq_mul, mul_one]
          norm_num [Nat.choose]
  have h1 := hcol_lb true
  have h2 := hcol_lb false
  have htot := rectCount_eq_red_add_blue f
  have hb_le : b ≤ 7 := by
    calc b ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_filter_le _ _
      _ = 7 := by simp
  rw [hS_true] at h1; rw [hS_false] at h2; rw [hf] at htot
  -- Summing the two inequalities gives 28 ≤ 28, forcing equality for both colors.
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Theorem 3A**: Any `5 × 7` layer with constant columns (fixed by a 5-cycle on rows)
contains at least `90` monochromatic rectangles. -/
theorem grid5x7_const_cols_rectCount_ge (f : Coloring2D 5 7)
    (hconst : ∀ (i₁ i₂ : Fin 5) (j : Fin 7), f i₁ j = f i₂ j) :
    90 ≤ rectCount f := by
  -- Every row is identical to row 0! So every column pair agreeing on row 0 has k = 5 (C(5,2)=10 rects)!
  rw [rectCount_eq_sum_kCol_choose]
  have hr := choose_two_add_sub_ge 7 (rowWt f 0) (by
    calc rowWt f 0 ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_filter_le _ _
      _ = 7 := by simp)
  norm_num [Nat.choose] at hr
  -- Total agreeing column pairs on row 0 is at least 9; each contributes C(5,2) = 10!
  have hterm : ∀ p ∈ orderedPairs 7,
      (if f 0 p.1 = f 0 p.2 then 10 else 0) ≤
      (kCol f true p.1 p.2).choose 2 + (kCol f false p.1 p.2).choose 2 := by
    intro p _
    by_cases heq : f 0 p.1 = f 0 p.2
    · simp only [heq, ite_true]
      cases hc : f 0 p.1
      · have h5 : kCol f false p.1 p.2 = 5 := by
          unfold kCol
          have : Finset.univ.filter (fun i : Fin 5 => f i p.1 = false ∧ f i p.2 = false) = Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [hconst i 0 p.1, hconst i 0 p.2, ← heq, hc]; exact ⟨rfl, rfl⟩
          rw [this, Finset.card_univ, Fintype.card_fin]
        rw [h5]; norm_num [Nat.choose]
      · have h5 : kCol f true p.1 p.2 = 5 := by
          unfold kCol
          have : Finset.univ.filter (fun i : Fin 5 => f i p.1 = true ∧ f i p.2 = true) = Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [hconst i 0 p.1, hconst i 0 p.2, ← heq, hc]; exact ⟨rfl, rfl⟩
          rw [this, Finset.card_univ, Fintype.card_fin]
        rw [h5]; norm_num [Nat.choose]
    · simp [heq]
  have hsum_ge := Finset.sum_le_sum hterm
  have hcount : 9 ≤ ((orderedPairs 7).filter (fun p => f 0 p.1 = f 0 p.2)).card := by
    have hrow : ((orderedPairs 7).filter (fun p => f 0 p.1 = f 0 p.2)).card =
        (rowWt f 0).choose 2 + (7 - rowWt f 0).choose 2 := by
      have hsp := sum_kCol_eq_sum_rowWt (fun (_ : Fin 1) j => f 0 j)
      have h1 : ∀ p ∈ orderedPairs 7,
          kCol (fun (_ : Fin 1) j => f 0 j) true p.1 p.2 +
          kCol (fun (_ : Fin 1) j => f 0 j) false p.1 p.2 =
          if f 0 p.1 = f 0 p.2 then 1 else 0 := by
        intro p _
        unfold kCol
        cases h1 : f 0 p.1 <;> cases h2 : f 0 p.2 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl h1] at hsp
      simp only [Finset.sum_boole, Nat.cast_id, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at hsp
      exact hsp
    omega
  have h10 : ∑ p ∈ orderedPairs 7, (if f 0 p.1 = f 0 p.2 then 10 else 0) =
      ((orderedPairs 7).filter (fun p => f 0 p.1 = f 0 p.2)).card * 10 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  omega

/-- **Theorem 3B**: Any `5 × 7` layer with constant rows (fixed by a 7-cycle on columns)
contains at least `84` monochromatic rectangles. -/
theorem grid5x7_const_rows_rectCount_ge (f : Coloring2D 5 7)
    (hconst : ∀ (i : Fin 5) (j₁ j₂ : Fin 7), f i j₁ = f i j₂) :
    84 ≤ rectCount f := by
  rw [← rectCount_transpose f, rectCount_eq_sum_kCol_choose]
  have hc := choose_two_add_sub_ge 5 (colWt f 0) (by
    calc colWt f 0 ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp)
  norm_num [Nat.choose] at hc
  have hterm : ∀ p ∈ orderedPairs 5,
      (if f p.1 0 = f p.2 0 then 21 else 0) ≤
      (kCol (transpose2D f) true p.1 p.2).choose 2 + (kCol (transpose2D f) false p.1 p.2).choose 2 := by
    intro p _
    by_cases heq : f p.1 0 = f p.2 0
    · simp only [heq, ite_true]
      cases hc0 : f p.1 0
      · have h7 : kCol (transpose2D f) false p.1 p.2 = 7 := by
          unfold kCol transpose2D
          have : Finset.univ.filter (fun j : Fin 7 => f p.1 j = false ∧ f p.2 j = false) = Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [hconst p.1 j 0, hconst p.2 j 0, ← heq, hc0]; exact ⟨rfl, rfl⟩
          rw [this, Finset.card_univ, Fintype.card_fin]
        rw [h7]; norm_num [Nat.choose]
      · have h7 : kCol (transpose2D f) true p.1 p.2 = 7 := by
          unfold kCol transpose2D
          have : Finset.univ.filter (fun j : Fin 7 => f p.1 j = true ∧ f p.2 j = true) = Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [hconst p.1 j 0, hconst p.2 j 0, ← heq, hc0]; exact ⟨rfl, rfl⟩
          rw [this, Finset.card_univ, Fintype.card_fin]
        rw [h7]; norm_num [Nat.choose]
    · simp [heq]
  have hsum_ge := Finset.sum_le_sum hterm
  have hcount : 4 ≤ ((orderedPairs 5).filter (fun p => f p.1 0 = f p.2 0)).card := by
    have hrow : ((orderedPairs 5).filter (fun p => f p.1 0 = f p.2 0)).card =
        (colWt f 0).choose 2 + (5 - colWt f 0).choose 2 := by
      have hsp := sum_kCol_eq_sum_rowWt (fun (_ : Fin 1) i => f i 0)
      have h1 : ∀ p ∈ orderedPairs 5,
          kCol (fun (_ : Fin 1) i => f i 0) true p.1 p.2 +
          kCol (fun (_ : Fin 1) i => f i 0) false p.1 p.2 =
          if f p.1 0 = f p.2 0 then 1 else 0 := by
        intro p _; unfold kCol; cases h1 : f p.1 0 <;> cases h2 : f p.2 0 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl h1] at hsp
      simp only [Finset.sum_boole, Nat.cast_id, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at hsp
      exact hsp
    omega
  have h21 : ∑ p ∈ orderedPairs 5, (if f p.1 0 = f p.2 0 then 21 else 0) =
      ((orderedPairs 5).filter (fun p => f p.1 0 = f p.2 0)).card * 21 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  omega

/-- **Theorem 3C (No Fixed Layer under 5-Cycle or 7-Cycle for `c ≥ 44`, in particular `c ∈ {51, 52}`)**:
In ANY box-free coloring `f : Coloring3D 5 7 c` with `c ≥ 44`, NO layer `z₀` can have
`rectCount (layer f z₀) ≥ 84` (hence no layer is row-constant or column-constant)! -/
theorem grid5x7_no_heavy_layer {c : ℕ} (hc : 44 ≤ c) (f : Coloring3D 5 7 c) (hf : IsBoxFree f)
    (z₀ : Fin c) : rectCount (layer f z₀) < 84 := by
  by_contra hge
  push Not at hge
  -- Total rectangles across all c layers ≤ 2 * C(5,2) * C(7,2) = 420
  have htot_le : ∑ z : Fin c, rectCount (layer f z) ≤ 420 := by
    rw [sum_layer_rectCount_eq_sum_slotMult]
    have hzero := (isBoxFree_iff_boxCount_eq_zero f).mp hf
    rw [boxCount_eq_sum_choose_slotMult] at hzero
    have hslot_le : ∀ col : Bool, ∀ q ∈ orderedPairs 5 ×ˢ orderedPairs 7, slotMult f q col ≤ 1 := by
      intro col q hq
      have hch0 : (slotMult f q col).choose 2 = 0 := by
        have h1 := Finset.sum_eq_zero_iff.mp hzero col (Finset.mem_univ col)
        exact Finset.sum_eq_zero_iff.mp h1 q hq
      by_contra h2
      push Not at h2
      have hge1 : 1 ≤ (slotMult f q col).choose 2 := by
        have : 2 * (slotMult f q col).choose 2 = slotMult f q col * (slotMult f q col - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
        have hmul : 2 ≤ slotMult f q col * (slotMult f q col - 1) := by
          calc 2 = 2 * 1 := by ring
            _ ≤ slotMult f q col * (slotMult f q col - 1) := Nat.mul_le_mul h2 (by omega)
        omega
      omega
    calc ∑ col : Bool, ∑ q ∈ orderedPairs 5 ×ˢ orderedPairs 7, slotMult f q col
        ≤ ∑ _col : Bool, ∑ _q ∈ orderedPairs 5 ×ˢ orderedPairs 7, 1 :=
          Finset.sum_le_sum (fun col _ => Finset.sum_le_sum (fun q hq => hslot_le col q hq))
      _ = 420 := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, card_orderedPairs]
          decide
  -- Sum over remaining c - 1 layers is at least 8 * (c - 1) ≥ 8 * 43 = 344; plus ≥ 84 gives ≥ 428 > 420!
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin c)))
    (f := fun z => rectCount (layer f z)) (Finset.mem_univ z₀)
  have hrest_ge : (c - 1) * 8 ≤ ∑ z ∈ Finset.univ.erase z₀, rectCount (layer f z) := by
    calc (c - 1) * 8 = ∑ _z ∈ Finset.univ.erase z₀, 8 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun z _ => le_trans rho_5_7_ge (rho_le _))
  omega

/-! ### Part 4: Formal Orbit-Divisibility Obstructions for Axis-Preserving Automorphisms -/

/-- Forward orbit of `z` under a permutation `τ` of `Fin c`. -/
private noncomputable def permOrbit {c : ℕ} (τ : Equiv.Perm (Fin c)) (z : Fin c) : Finset (Fin c) := by
  classical
  exact Finset.univ.filter (fun w => ∃ k : ℕ, (τ ^ k) z = w)

private lemma exists_pos_pow_fix {c : ℕ} (τ : Equiv.Perm (Fin c)) (z : Fin c) :
    ∃ k : ℕ, 0 < k ∧ (τ ^ k) z = z := by
  have hnotinj : ¬ Function.Injective (fun k : Fin (c + 1) => (τ ^ k.1) z) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, heq, hne⟩
  have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by
    have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · refine ⟨j.1 - i.1, by omega, ?_⟩
    have h1 : (τ ^ i.1) ((τ ^ (j.1 - i.1)) z) = (τ ^ i.1) z := by
      have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
      rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]; exact heq.symm
    exact (τ ^ i.1).injective h1
  · refine ⟨i.1 - j.1, by omega, ?_⟩
    have h1 : (τ ^ j.1) ((τ ^ (i.1 - j.1)) z) = (τ ^ j.1) z := by
      have hadd : j.1 + (i.1 - j.1) = i.1 := by omega
      rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]; exact heq
    exact (τ ^ j.1).injective h1

private lemma permOrbit_card_fixes {c : ℕ} (τ : Equiv.Perm (Fin c)) (z : Fin c) :
    (τ ^ (permOrbit τ z).card) z = z := by
  classical
  let d := Nat.find (exists_pos_pow_fix τ z)
  have hd : 0 < d ∧ (τ ^ d) z = z := Nat.find_spec (exists_pos_pow_fix τ z)
  have hmin : ∀ m, m < d → ¬ (0 < m ∧ (τ ^ m) z = z) := fun m hm => Nat.find_min (exists_pos_pow_fix τ z) hm
  have hpow_mul : ∀ q : ℕ, (τ ^ (d * q)) z = z := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hd.2]
  have hpow_mod : ∀ k : ℕ, (τ ^ k) z = (τ ^ (k % d)) z := by
    intro k
    have hdm : k = k % d + d * (k / d) := by have := Nat.div_add_mod k d; omega
    conv_lhs => rw [hdm, pow_add, Equiv.Perm.mul_apply, hpow_mul]
  have horb_eq : permOrbit τ z = Finset.univ.image (fun i : Fin d => (τ ^ i.1) z) := by
    ext w
    simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k % d, Nat.mod_lt k hd.1⟩, (hpow_mod k).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  have hinj : Function.Injective (fun i : Fin d => (τ ^ i.1) z) := by
    intro i j heq
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hfix : (τ ^ (j.1 - i.1)) z = z := by
        have h1 : (τ ^ i.1) ((τ ^ (j.1 - i.1)) z) = (τ ^ i.1) z := by
          have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
          rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]; exact heq.symm
        exact (τ ^ i.1).injective h1
      exact hmin (j.1 - i.1) (by omega) ⟨by omega, hfix⟩
    · have hfix : (τ ^ (i.1 - j.1)) z = z := by
        have h1 : (τ ^ j.1) ((τ ^ (i.1 - j.1)) z) = (τ ^ j.1) z := by
          have hadd : j.1 + (i.1 - j.1) = i.1 := by omega
          rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]; exact heq
        exact (τ ^ j.1).injective h1
      exact hmin (i.1 - j.1) (by omega) ⟨by omega, hfix⟩
  have hcard : (permOrbit τ z).card = d := by
    rw [horb_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hcard]; exact hd.2

private lemma mem_permOrbit_symm {c : ℕ} (τ : Equiv.Perm (Fin c)) {z w : Fin c}
    (hw : w ∈ permOrbit τ z) : z ∈ permOrbit τ w := by
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with ⟨k, rfl⟩
  rcases exists_pos_pow_fix τ z with ⟨d, hdpos, hdfix⟩
  have hpow_mul : ∀ q : ℕ, (τ ^ (d * q)) z = z := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hdfix]
  let q := k / d + 1
  have hge : k ≤ d * q := by
    have h1 := Nat.lt_div_mul_add (a := k) hdpos
    dsimp only [q]; rw [mul_add, mul_one, mul_comm d (k / d)]; omega
  refine ⟨d * q - k, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hge, hpow_mul]

private lemma permOrbit_eq_of_mem {c : ℕ} (τ : Equiv.Perm (Fin c)) {z w : Fin c}
    (hw : w ∈ permOrbit τ z) : permOrbit τ w = permOrbit τ z := by
  have htrans : ∀ {u v x : Fin c}, v ∈ permOrbit τ u → x ∈ permOrbit τ v → x ∈ permOrbit τ u := by
    intro u v x hv hx
    simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hv hx ⊢
    rcases hv with ⟨k₁, rfl⟩; rcases hx with ⟨k₂, rfl⟩
    exact ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  ext x
  exact ⟨fun hx => htrans hw hx, fun hx => htrans (mem_permOrbit_symm τ hw) hx⟩

private lemma dvd_of_all_permOrbit_dvd {c p : ℕ} (τ : Equiv.Perm (Fin c))
    (hdvd : ∀ z : Fin c, p ∣ (permOrbit τ z).card) : p ∣ c := by
  classical
  let orbits : Finset (Finset (Fin c)) := Finset.univ.image (permOrbit τ)
  have hdisj : Set.PairwiseDisjoint (orbits : Set (Finset (Fin c))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hO₁ hO₂
    rcases hO₁ with ⟨z₁, _, rfl⟩
    rcases hO₂ with ⟨z₂, _, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    rw [← permOrbit_eq_of_mem τ hx₁, permOrbit_eq_of_mem τ hx₂]
  have hunion : orbits.biUnion id = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true, orbits, Finset.mem_image]
    exact ⟨permOrbit τ z, ⟨z, trivial, rfl⟩,
      by simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩⟩
  have hcard : c = ∑ O ∈ orbits, O.card := by
    have h1 := Finset.card_biUnion hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  rw [hcard]
  refine Finset.dvd_sum (fun O hO => ?_)
  rcases Finset.mem_image.mp hO with ⟨z, _, rfl⟩
  exact hdvd z

/-- **Theorem 3D (Row 5-Cycle Automorphism Obstruction)**:
If a box-free coloring `f : Coloring3D 5 7 c` with `c ≥ 44` is invariant under an axis-preserving
map `(x, y, z) ↦ (π x, y, τ z)` where `π` is a 5-cycle on `Fin 5` (`π ^ 5 = 1`, transitive) and
`τ` is any permutation of the `c` layers, then `5 ∣ c` (in particular, `c ≠ 51` and `c ≠ 52`). -/
theorem grid5x7_row_5cycle_dvd {c : ℕ} (hc : 44 ≤ c) (f : Coloring3D 5 7 c) (hf : IsBoxFree f)
    (π : Equiv.Perm (Fin 5)) (hπ5 : π ^ 5 = 1) (hπtrans : ∀ i₁ i₂ : Fin 5, ∃ k : ℕ, (π ^ k) i₁ = i₂)
    (τ : Equiv.Perm (Fin c)) (hinv : ∀ i j z, f (π i) j (τ z) = f i j z) :
    5 ∣ c ∧ c ≠ 51 ∧ c ≠ 52 := by
  have hinv_pow : ∀ (k : ℕ) (i : Fin 5) (j : Fin 7) (z : Fin c),
      f ((π ^ k) i) j ((τ ^ k) z) = f i j z := by
    intro k
    induction k with
    | zero => intro i j z; simp
    | succ k ih =>
      intro i j z
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, ih]
  have hdvd : 5 ∣ c := by
    refine dvd_of_all_permOrbit_dvd τ (fun z => ?_)
    by_contra hndvd
    let ℓ := (permOrbit τ z).card
    have hfix : (τ ^ ℓ) z = z := permOrbit_card_fixes τ z
    have hpow_fix : ∀ m : ℕ, (τ ^ (ℓ * m)) z = z := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hfix]
    have hmod_ne : ℓ % 5 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    let m : ℕ := if ℓ % 5 = 1 then 1 else if ℓ % 5 = 2 then 3 else if ℓ % 5 = 3 then 2 else 4
    have hlm : (ℓ * m) % 5 = 1 := by
      have hcases : ℓ % 5 = 1 ∨ ℓ % 5 = 2 ∨ ℓ % 5 = 3 ∨ ℓ % 5 = 4 := by omega
      rcases hcases with h | h | h | h <;> (simp [m, h]; try omega)
    have hπ_lm : π ^ (ℓ * m) = π := by
      have hdm : ℓ * m = 5 * (ℓ * m / 5) + 1 := by omega
      rw [hdm, pow_add, pow_mul, hπ5, one_pow, one_mul, pow_one]
    have hstep : ∀ i j, f (π i) j z = f i j z := by
      intro i j
      have h1 := hinv_pow (ℓ * m) i j z
      rw [hπ_lm, hpow_fix m] at h1
      exact h1
    have hstep_pow : ∀ k i j, f ((π ^ k) i) j z = f i j z := by
      intro k; induction k with
      | zero => intro i j; simp
      | succ k ih => intro i j; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    have hconst : ∀ (i₁ i₂ : Fin 5) (j : Fin 7), layer f z i₁ j = layer f z i₂ j := by
      intro i₁ i₂ j
      rcases hπtrans i₁ i₂ with ⟨k, rfl⟩
      exact (hstep_pow k i₁ j).symm
    have h90 := grid5x7_const_cols_rectCount_ge (layer f z) hconst
    have hlt := grid5x7_no_heavy_layer hc f hf z
    omega
  exact ⟨hdvd, by omega, by omega⟩

/-- **Theorem 3E (Column 7-Cycle Automorphism Obstruction)**:
If a box-free coloring `f : Coloring3D 5 7 c` with `c ≥ 44` is invariant under an axis-preserving
map `(x, y, z) ↦ (x, σ y, τ z)` where `σ` is a 7-cycle on `Fin 7` (`σ ^ 7 = 1`, transitive) and
`τ` is any permutation of the `c` layers, then `7 ∣ c` (in particular, `c ≠ 51` and `c ≠ 52`). -/
theorem grid5x7_col_7cycle_dvd {c : ℕ} (hc : 44 ≤ c) (f : Coloring3D 5 7 c) (hf : IsBoxFree f)
    (σ : Equiv.Perm (Fin 7)) (hσ7 : σ ^ 7 = 1) (hσtrans : ∀ j₁ j₂ : Fin 7, ∃ k : ℕ, (σ ^ k) j₁ = j₂)
    (τ : Equiv.Perm (Fin c)) (hinv : ∀ i j z, f i (σ j) (τ z) = f i j z) :
    7 ∣ c ∧ c ≠ 51 ∧ c ≠ 52 := by
  have hinv_pow : ∀ (k : ℕ) (i : Fin 5) (j : Fin 7) (z : Fin c),
      f i ((σ ^ k) j) ((τ ^ k) z) = f i j z := by
    intro k
    induction k with
    | zero => intro i j z; simp
    | succ k ih =>
      intro i j z
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, ih]
  have hdvd : 7 ∣ c := by
    refine dvd_of_all_permOrbit_dvd τ (fun z => ?_)
    by_contra hndvd
    let ℓ := (permOrbit τ z).card
    have hfix : (τ ^ ℓ) z = z := permOrbit_card_fixes τ z
    have hpow_fix : ∀ m : ℕ, (τ ^ (ℓ * m)) z = z := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hfix]
    have hmod_ne : ℓ % 7 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    let m : ℕ :=
      if ℓ % 7 = 1 then 1 else if ℓ % 7 = 2 then 4 else if ℓ % 7 = 3 then 5
      else if ℓ % 7 = 4 then 2 else if ℓ % 7 = 5 then 3 else 6
    have hlm : (ℓ * m) % 7 = 1 := by
      have hcases : ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 3 ∨ ℓ % 7 = 4 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h <;> (simp [m, h]; try omega)
    have hσ_lm : σ ^ (ℓ * m) = σ := by
      have hdm : ℓ * m = 7 * (ℓ * m / 7) + 1 := by omega
      rw [hdm, pow_add, pow_mul, hσ7, one_pow, one_mul, pow_one]
    have hstep : ∀ i j, f i (σ j) z = f i j z := by
      intro i j
      have h1 := hinv_pow (ℓ * m) i j z
      rw [hσ_lm, hpow_fix m] at h1
      exact h1
    have hstep_pow : ∀ k i j, f i ((σ ^ k) j) z = f i j z := by
      intro k; induction k with
      | zero => intro i j; simp
      | succ k ih => intro i j; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    have hconst : ∀ (i : Fin 5) (j₁ j₂ : Fin 7), layer f z i j₁ = layer f z i j₂ := by
      intro i j₁ j₂
      rcases hσtrans j₁ j₂ with ⟨k, rfl⟩
      exact (hstep_pow k i j₁).symm
    have h84 := grid5x7_const_rows_rectCount_ge (layer f z) hconst
    have hlt := grid5x7_no_heavy_layer hc f hf z
    omega
  exact ⟨hdvd, by omega, by omega⟩

end BoxFree
