import BoxFree.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Parity-Sharpened Lower Bounds on `ρ(a, b)` and `m(21) ≥ 1050`

We prove:
1. **Plain Convexity Lower Bound** (exact piecewise-linear envelope) for arbitrary `[a] × [b]`.
2. **Parity-Sharpened Lower Bound** for any odd-row grid `[a] × [b]` (via the identity
   `k_R(j₁, j₂) - k_B(j₁, j₂) = colWt(j₁) + colWt(j₂) - a`).
3. **Infinite Family Theorem (`n = 4m + 1`)**: for every `m ≥ 1`,
   `ρ(4m + 1, 4m + 1) ≥ 2m²(m - 1)(4m + 1) + 2m²`, strictly beating plain convexity by `+2m²`.
   - `m = 1`: `ρ(5, 5) ≥ 2` (recovering Alm & Miller Theorem 5.1)
   - `m = 2`: `ρ(9, 9) ≥ 80`, hence `N(9, 9) ≤ 32` (improving Table 1 `36 → 32`)
   - `m = 3`: `ρ(13, 13) ≥ 486`
   - `m = 4`: `ρ(17, 17) ≥ 1664`
   - `m = 5`: `ρ(21, 21) ≥ 4250`, hence `m(21) ≥ 1050` (improving Corollary 7.7 by 50×!)
4. **All 18 Improved `[AM2026, Table 1]` Upper Bounds** (`7 ≤ a ≤ b ≤ 12`, `b ≥ 9`):
   the two parity-sharpened bounds `ρ(7, 9) ≥ 42` (`N(7, 9) ≤ 36`) and
   `ρ(9, 9) ≥ 80` (`N(9, 9) ≤ 32`) are new, while the 16 plain-convexity bounds
   match Genkin (2026, v1, Table 2).
-/

namespace BoxFree

/-- Number of rows in which columns `j₁` and `j₂` both have color `col`. -/
def kCol {a b : ℕ} (f : Coloring2D a b) (col : Bool) (j₁ j₂ : Fin b) : ℕ :=
  (Finset.univ.filter (fun i : Fin a => f i j₁ = col ∧ f i j₂ = col)).card

/-- Number of `true` entries in row `i`. -/
def rowWt {a b : ℕ} (f : Coloring2D a b) (i : Fin a) : ℕ :=
  (Finset.univ.filter (fun j : Fin b => f i j = true)).card

/-- Number of `true` entries in column `j`. -/
def colWt {a b : ℕ} (f : Coloring2D a b) (j : Fin b) : ℕ :=
  (Finset.univ.filter (fun i : Fin a => f i j = true)).card

/-- Transposing a 2D coloring preserves `rectCount`. -/
def transpose2D {a b : ℕ} (f : Coloring2D a b) : Coloring2D b a :=
  fun y x => f x y

lemma rectCount_transpose {a b : ℕ} (f : Coloring2D a b) :
    rectCount (transpose2D f) = rectCount f := by
  unfold rectCount
  refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
    rcases hq with ⟨⟨h1, h2⟩, hx, hy, h3, h4, h5⟩
    exact ⟨⟨h2, h1⟩, hy, hx, h4, h3, h5⟩
  · intro q₁ _ q₂ _ heq
    cases q₁; cases q₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨h1, h2⟩, hx, hy, h3, h4, h5⟩
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h2, h1⟩, hy, hx, h4, h3, h5⟩

lemma rho_comm (a b : ℕ) : rho a b = rho b a := by
  apply le_antisymm
  · refine le_rho (fun f => ?_)
    rw [← rectCount_transpose f]; exact rho_le _
  · refine le_rho (fun f => ?_)
    rw [← rectCount_transpose f]; exact rho_le _

/-- `rectCount f = ∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2).choose 2 + (kCol f false p.1 p.2).choose 2)`. -/
lemma rectCount_eq_sum_kCol_choose {a b : ℕ} (f : Coloring2D a b) :
    rectCount f =
    ∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2).choose 2 + (kCol f false p.1 p.2).choose 2) := by
  unfold rectCount
  have hcard : ((orderedPairs a ×ˢ orderedPairs b).filter
      (fun q => IsMonoRect f q.1.1 q.1.2 q.2.1 q.2.2)).card =
      ∑ p ∈ orderedPairs b, ((orderedPairs a).filter
        (fun r => IsMonoRect f r.1 r.2 p.1 p.2)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_product_right]
  rw [hcard]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hsplit : ((orderedPairs a).filter (fun r => IsMonoRect f r.1 r.2 p.1 p.2)).card =
      ((orderedPairs a).filter (fun r => IsMonoRect f r.1 r.2 p.1 p.2 ∧ f r.1 p.1 = true)).card +
      ((orderedPairs a).filter (fun r => IsMonoRect f r.1 r.2 p.1 p.2 ∧ f r.1 p.1 = false)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_union]
      cases f r.1 p.1 <;> simp
    · rw [Finset.disjoint_filter]; intro r _ h1 h2; rw [h1.2] at h2; cases h2.2
  rw [hsplit]
  have hcol : ∀ col : Bool,
      ((orderedPairs a).filter (fun r => IsMonoRect f r.1 r.2 p.1 p.2 ∧ f r.1 p.1 = col)).card =
      (kCol f col p.1 p.2).choose 2 := by
    intro col
    let S : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => f i p.1 = col ∧ f i p.2 = col)
    change _ = S.card.choose 2
    rw [← Finset.card_powersetCard 2 S]
    refine Finset.card_bij (fun r _ => {r.1, r.2}) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, IsMonoRect] at hr
      rw [Finset.mem_powersetCard]
      rcases hr with ⟨hlt, ⟨_, _, h1, h2, h3⟩, hc⟩
      refine ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [show i ∈ S ↔ (f i p.1 = col ∧ f i p.2 = col) by simp [S]]
      rcases hi with rfl | rfl
      · exact ⟨hc, h1.trans hc⟩
      · exact ⟨h2.trans hc, h3.trans hc⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hr₁ hr₂
      have h1m : r₁.1 ∈ ({r₂.1, r₂.2} : Finset (Fin a)) := by rw [← heq]; simp
      have h2m : r₁.2 ∈ ({r₂.1, r₂.2} : Finset (Fin a)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
      have hu : f u p.1 = col ∧ f u p.2 = col := by simpa [S] using hs.1 (by simp)
      have hv : f v p.1 = col ∧ f v p.2 = col := by simpa [S] using hs.1 (by simp)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨by simp [orderedPairs, hlt],
          ⟨hlt, hp, hu.2.trans hu.1.symm, hv.1.trans hu.1.symm, hv.2.trans hu.1.symm⟩, hu.1⟩
      · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩
        rw [Finset.mem_filter]
        exact ⟨by simp [orderedPairs, hgt],
          ⟨hgt, hp, hv.2.trans hv.1.symm, hu.1.trans hv.1.symm, hu.2.trans hv.1.symm⟩, hv.1⟩
  rw [hcol true, hcol false]

/-- Sum of `kCol f true p.1 p.2 + kCol f false p.1 p.2` equals the row-wise sum of same-color pairs. -/
lemma sum_kCol_eq_sum_rowWt {a b : ℕ} (f : Coloring2D a b) :
    ∑ p ∈ orderedPairs b, (kCol f true p.1 p.2 + kCol f false p.1 p.2) =
    ∑ i : Fin a, ((rowWt f i).choose 2 + (b - rowWt f i).choose 2) := by
  have h1 : ∀ i : Fin a,
      (rowWt f i).choose 2 + (b - rowWt f i).choose 2 =
      ((orderedPairs b).filter (fun p => f i p.1 = true ∧ f i p.2 = true)).card +
      ((orderedPairs b).filter (fun p => f i p.1 = false ∧ f i p.2 = false)).card := by
    intro i
    have hfor : ∀ col : Bool,
        ((Finset.univ.filter (fun j : Fin b => f i j = col)).card).choose 2 =
        ((orderedPairs b).filter (fun p => f i p.1 = col ∧ f i p.2 = col)).card := by
      intro col
      let T : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => f i j = col)
      change T.card.choose 2 = _
      rw [← Finset.card_powersetCard 2 T]
      symm
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (ne_of_lt hp.1)⟩
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [show j ∈ T ↔ f i j = col by simp [T]]
        rcases hj with rfl | rfl
        · exact hp.2.1
        · exact hp.2.2
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin b)) := by rw [← heq]; simp
        have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin b)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
        ext <;> omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
        have hu : f i u = col := by simpa [T] using hs.1 (by simp)
        have hv : f i v = col := by simpa [T] using hs.1 (by simp)
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · refine ⟨(u, v), ?_, rfl⟩; simp [orderedPairs, hlt, hu, hv]
        · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩; simp [orderedPairs, hgt, hu, hv]
    have hcomp : (Finset.univ.filter (fun j : Fin b => f i j = false)).card = b - rowWt f i := by
      unfold rowWt
      have htot : (Finset.univ.filter (fun j : Fin b => f i j = true)).card +
                  (Finset.univ.filter (fun j : Fin b => f i j = false)).card = b := by
        rw [← Finset.card_union_of_disjoint]
        · have : Finset.univ.filter (fun j : Fin b => f i j = true) ∪
                 Finset.univ.filter (fun j : Fin b => f i j = false) = Finset.univ := by
            ext j; cases f i j <;> simp
          rw [this, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; cases h2
      omega
    rw [← hcomp]; unfold rowWt; rw [hfor true, hfor false]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  · simp_rw [kCol, Finset.card_filter]; exact Finset.sum_comm
  · simp_rw [kCol, Finset.card_filter]; exact Finset.sum_comm

/-- Elementary row-contribution lower bound: `C(r, 2) + C(b - r, 2) ≥ C(b/2, 2) + C(b - b/2, 2)`. -/
lemma choose_two_add_sub_ge (b r : ℕ) (hr : r ≤ b) :
    (b / 2).choose 2 + (b - b / 2).choose 2 ≤ r.choose 2 + (b - r).choose 2 := by
  have h2 : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := by
    intro n; rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  suffices h : 2 * ((b / 2).choose 2 + (b - b / 2).choose 2) ≤ 2 * (r.choose 2 + (b - r).choose 2) by
    omega
  rw [mul_add, mul_add, h2, h2, h2, h2]
  have hz : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n; cases n with | zero => simp | succ k => push_cast; ring
  have hgoal : (((b / 2) * (b / 2 - 1) + (b - b / 2) * (b - b / 2 - 1) : ℕ) : ℤ) ≤
               ((r * (r - 1) + (b - r) * (b - r - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, hz, hz, hz, hz]
    have h1 : ((b - b / 2 : ℕ) : ℤ) = (b : ℤ) - ((b / 2 : ℕ) : ℤ) := by omega
    have h2' : ((b - r : ℕ) : ℤ) = (b : ℤ) - (r : ℤ) := by omega
    rw [h1, h2']
    have hq : 2 * (b / 2) = b ∨ 2 * (b / 2) + 1 = b := by omega
    rcases hq with he | ho
    · have hez : 2 * ((b / 2 : ℕ) : ℤ) = (b : ℤ) := by omega
      nlinarith [sq_nonneg ((r : ℤ) - ((b / 2 : ℕ) : ℤ))]
    · have hoz : 2 * ((b / 2 : ℕ) : ℤ) + 1 = (b : ℤ) := by omega
      have hprod : ((r : ℤ) - ((b / 2 : ℕ) : ℤ)) * ((r : ℤ) - ((b / 2 : ℕ) : ℤ) - 1) ≥ 0 := by
        rcases le_or_gt r (b / 2) with hle | hgt
        · have : (r : ℤ) - ((b / 2 : ℕ) : ℤ) ≤ 0 := by omega
          nlinarith
        · have : (r : ℤ) - ((b / 2 : ℕ) : ℤ) - 1 ≥ 0 := by omega
          nlinarith
      nlinarith
  exact_mod_cast hgoal

/-- Lower bound on total same-color column pairs `S`. -/
lemma sum_kCol_ge {a b : ℕ} (f : Coloring2D a b) :
    a * ((b / 2).choose 2 + (b - b / 2).choose 2) ≤
    ∑ p ∈ orderedPairs b, (kCol f true p.1 p.2 + kCol f false p.1 p.2) := by
  rw [sum_kCol_eq_sum_rowWt]
  calc a * ((b / 2).choose 2 + (b - b / 2).choose 2)
      = ∑ _i : Fin a, ((b / 2).choose 2 + (b - b / 2).choose 2) := by simp
    _ ≤ ∑ i : Fin a, ((rowWt f i).choose 2 + (b - rowWt f i).choose 2) := by
        refine Finset.sum_le_sum (fun i _ => choose_two_add_sub_ge b (rowWt f i) ?_)
        calc rowWt f i ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_filter_le _ _
          _ = b := by simp

/-- **Key Parity Identity**: for any two columns `j₁, j₂`,
`kCol f true j₁ j₂ - kCol f false j₁ j₂ = colWt f j₁ + colWt f j₂ - a` (in `ℤ`). -/
lemma kCol_sub_eq_colWt {a b : ℕ} (f : Coloring2D a b) (j₁ j₂ : Fin b) :
    (kCol f true j₁ j₂ : ℤ) - (kCol f false j₁ j₂ : ℤ) =
    (colWt f j₁ : ℤ) + (colWt f j₂ : ℤ) - (a : ℤ) := by
  have hterm : ∀ i : Fin a,
      ((if f i j₁ = true ∧ f i j₂ = true then (1 : ℤ) else 0) -
       (if f i j₁ = false ∧ f i j₂ = false then (1 : ℤ) else 0)) =
      (if f i j₁ = true then (1 : ℤ) else 0) +
      (if f i j₂ = true then (1 : ℤ) else 0) - 1 := by
    intro i; cases f i j₁ <;> cases f i j₂ <;> decide
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin a))) rfl (fun i _ => hterm i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  simpa [kCol, colWt] using hsum

/-- **General Plain Convexity Lower Bound**: for ANY integer `q`,
`2 * rectCount f ≥ 2 * q * S_min - 2 * C(b, 2) * q * (q + 1)` (in `ℤ`). -/
theorem plain_convex_bound_int {a b : ℕ} (f : Coloring2D a b) (q : ℤ) :
    2 * q * (a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) -
      2 * (b.choose 2 : ℤ) * q * (q + 1) ≤ 2 * (rectCount f : ℤ) := by
  have h2 : ∀ n : ℕ, (2 * n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n
    have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rw [← Nat.choose_two_right] at h
    cases n with
    | zero => simp
    | succ k =>
      have hk : ((2 * (k + 1).choose 2 : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by
        exact_mod_cast (by simpa using h : 2 * (k + 1).choose 2 = (k + 1) * k)
      push_cast at hk ⊢; linarith
  have hlin : ∀ k : ℕ, 2 * q * (k : ℤ) - q * (q + 1) ≤ (2 * k.choose 2 : ℤ) := by
    intro k
    rw [h2]
    have hprod : ((k : ℤ) - q) * ((k : ℤ) - q - 1) ≥ 0 := by
      rcases le_or_gt (k : ℤ) q with hle | hgt
      · nlinarith
      · have : (k : ℤ) - q - 1 ≥ 0 := by omega
        nlinarith
    nlinarith
  rw [rectCount_eq_sum_kCol_choose]
  push_cast
  rw [Finset.mul_sum]
  have hsum_le : ∑ p ∈ orderedPairs b,
      ((2 * q * (kCol f true p.1 p.2 : ℤ) - q * (q + 1)) +
       (2 * q * (kCol f false p.1 p.2 : ℤ) - q * (q + 1))) ≤
      ∑ p ∈ orderedPairs b,
      (2 * ((kCol f true p.1 p.2).choose 2 + (kCol f false p.1 p.2).choose 2 : ℤ)) := by
    refine Finset.sum_le_sum (fun p _ => ?_)
    have ht := hlin (kCol f true p.1 p.2)
    have hf := hlin (kCol f false p.1 p.2)
    linarith
  have hlhs : ∑ p ∈ orderedPairs b,
      ((2 * q * (kCol f true p.1 p.2 : ℤ) - q * (q + 1)) +
       (2 * q * (kCol f false p.1 p.2 : ℤ) - q * (q + 1))) =
      2 * q * (∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ))) -
      2 * (b.choose 2 : ℤ) * q * (q + 1) := by
    have hre : ∀ p ∈ orderedPairs b,
        (2 * q * (kCol f true p.1 p.2 : ℤ) - q * (q + 1)) +
        (2 * q * (kCol f false p.1 p.2 : ℤ) - q * (q + 1)) =
        2 * q * ((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ)) - 2 * q * (q + 1) := by
      intro p _; ring
    rw [Finset.sum_congr rfl hre, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, card_orderedPairs, nsmul_eq_mul]
    ring
  have hS : (a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) ≤
      ∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ)) := by
    exact_mod_cast sum_kCol_ge f
  rcases le_or_gt 0 q with hq | hq
  · have hqS : 2 * q * (a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) ≤
        2 * q * ∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ)) :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    linarith
  · -- For q < 0, LHS ≤ 0 since S_min ≥ 0 and q * (q + 1) ≥ 0.
    have h1 : q * (q + 1) ≥ 0 := by nlinarith
    have h2' : (0 : ℤ) ≤ (a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) := by positivity
    have h3 : (0 : ℤ) ≤ (b.choose 2 : ℤ) := by positivity
    have h4 : (0 : ℤ) ≤ ∑ p ∈ orderedPairs b,
        (2 * (((kCol f true p.1 p.2).choose 2 : ℤ) + ((kCol f false p.1 p.2).choose 2 : ℤ))) := by
      positivity
    nlinarith

/-- **General Parity-Sharpened Lower Bound** for ANY odd `a` and ANY `m ≥ 1`:
using `m`-centered expansion and the forced `≥ C(b/2, 2) + C(b - b/2, 2)` same-parity column pairs,
`2 * rectCount f ≥ 2 * m * (m - 1) * C(b, 2) + (2*m - 1) * (S_min - 2*m*C(b, 2)) + (C(b/2, 2) + C(b - b/2, 2))`. -/
theorem parity_sharpened_bound_int {a b : ℕ} (ha : a % 2 = 1) (m : ℕ) (hm : 1 ≤ m)
    (f : Coloring2D a b) :
    2 * (m : ℤ) * ((m : ℤ) - 1) * (b.choose 2 : ℤ) +
    (2 * (m : ℤ) - 1) * ((a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) -
                          2 * (m : ℤ) * (b.choose 2 : ℤ)) +
    (((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) ≤
    2 * (rectCount f : ℤ) := by
  have h2 : ∀ n : ℕ, (2 * n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n
    have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rw [← Nat.choose_two_right] at h
    cases n with
    | zero => simp
    | succ k =>
      have hk : ((2 * (k + 1).choose 2 : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by
        exact_mod_cast (by simpa using h : 2 * (k + 1).choose 2 = (k + 1) * k)
      push_cast at hk ⊢; linarith
  -- Exact identity per pair p:
  have hid : ∀ p ∈ orderedPairs b,
      2 * (((kCol f true p.1 p.2).choose 2 : ℤ) + ((kCol f false p.1 p.2).choose 2 : ℤ)) =
      2 * (m : ℤ) * ((m : ℤ) - 1) +
      (2 * (m : ℤ) - 1) * (((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ)) - 2 * (m : ℤ)) +
      (((kCol f true p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 + ((kCol f false p.1 p.2 : ℤ) - (m : ℤ)) ^ 2) := by
    intro p _
    have ht := h2 (kCol f true p.1 p.2)
    have hf := h2 (kCol f false p.1 p.2)
    linarith [show ((kCol f true p.1 p.2 : ℤ) * ((kCol f true p.1 p.2 : ℤ) - 1)) +
                   ((kCol f false p.1 p.2 : ℤ) * ((kCol f false p.1 p.2 : ℤ) - 1)) =
                   2 * (m : ℤ) * ((m : ℤ) - 1) +
                   (2 * (m : ℤ) - 1) * (((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ)) - 2 * (m : ℤ)) +
                   (((kCol f true p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 + ((kCol f false p.1 p.2 : ℤ) - (m : ℤ)) ^ 2) by ring]
  -- Count same-parity column pairs:
  let oddCols : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => colWt f j % 2 = 1)
  let evenCols : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => colWt f j % 2 = 0)
  have hcard_oe : oddCols.card + evenCols.card = b := by
    rw [← Finset.card_union_of_disjoint]
    · have : oddCols ∪ evenCols = Finset.univ := by
        ext j; simp only [oddCols, evenCols, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]; rcases Nat.mod_two_eq_zero_or_one (colWt f j) with h | h <;> [right; left] <;> exact h
      rw [this, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; cases h2
  let samePar : Finset (Fin b × Fin b) :=
    (orderedPairs b).filter (fun p => colWt f p.1 % 2 = colWt f p.2 % 2)
  have hsame_card : samePar.card = oddCols.card.choose 2 + evenCols.card.choose 2 := by
    have hsp : samePar =
        ((orderedPairs b).filter (fun p => colWt f p.1 % 2 = 1 ∧ colWt f p.2 % 2 = 1)) ∪
        ((orderedPairs b).filter (fun p => colWt f p.1 % 2 = 0 ∧ colWt f p.2 % 2 = 0)) := by
      ext p; simp only [samePar, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨hp, heq⟩; by_cases h : colWt f p.1 % 2 = 1
        · left; exact ⟨hp, h, by omega⟩
        · right; exact ⟨hp, by omega, by omega⟩
      · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩) <;> exact ⟨hp, by omega⟩
    rw [hsp, Finset.card_union_of_disjoint]
    · have hbij : ∀ r : ℕ,
          ((orderedPairs b).filter (fun p => colWt f p.1 % 2 = r ∧ colWt f p.2 % 2 = r)).card =
          ((Finset.univ.filter (fun j : Fin b => colWt f j % 2 = r)).card).choose 2 := by
        intro r
        let T := Finset.univ.filter (fun j : Fin b => colWt f j % 2 = r)
        change _ = T.card.choose 2
        rw [← Finset.card_powersetCard 2 T]
        refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair (ne_of_lt hp.1)⟩
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rw [show j ∈ T ↔ colWt f j % 2 = r by simp [T]]
          rcases hj with rfl | rfl; exact hp.2.1; exact hp.2.2
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin b)) := by rw [← heq]; simp
          have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin b)) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
          ext <;> omega
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
          have hu : colWt f u % 2 = r := by simpa [T] using hs.1 (by simp)
          have hv : colWt f v % 2 = r := by simpa [T] using hs.1 (by simp)
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · refine ⟨(u, v), ?_, rfl⟩; simp [orderedPairs, hlt, hu, hv]
          · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩; simp [orderedPairs, hgt, hu, hv]
      rw [hbij 1, hbij 0]
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hsame_ge : (b / 2).choose 2 + (b - b / 2).choose 2 ≤ samePar.card := by
    rw [hsame_card, show evenCols.card = b - oddCols.card by omega]
    exact choose_two_add_sub_ge b oddCols.card (by omega)
  -- For every same-parity pair p, (kR - m)^2 + (kB - m)^2 ≥ 1!
  have hsq_ge : ∀ p ∈ orderedPairs b,
      (if p ∈ samePar then (1 : ℤ) else 0) ≤
      ((kCol f true p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 + ((kCol f false p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 := by
    intro p hp
    by_cases hsp : p ∈ samePar
    · simp only [hsp, ite_true]
      have hpar : colWt f p.1 % 2 = colWt f p.2 % 2 := (Finset.mem_filter.mp hsp).2
      have hdiff := kCol_sub_eq_colWt f p.1 p.2
      have hne : (kCol f true p.1 p.2 : ℤ) ≠ (kCol f false p.1 p.2 : ℤ) := by omega
      by_cases h1 : (kCol f true p.1 p.2 : ℤ) = (m : ℤ)
      · have h2' : (kCol f false p.1 p.2 : ℤ) - (m : ℤ) ≠ 0 := by omega
        have : ((kCol f false p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 ≥ 1 := by
          rcases lt_or_gt_of_ne h2' with hlt | hgt <;> nlinarith
        nlinarith [sq_nonneg ((kCol f true p.1 p.2 : ℤ) - (m : ℤ))]
      · have h1' : (kCol f true p.1 p.2 : ℤ) - (m : ℤ) ≠ 0 := by omega
        have : ((kCol f true p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 ≥ 1 := by
          rcases lt_or_gt_of_ne h1' with hlt | hgt <;> nlinarith
        nlinarith [sq_nonneg ((kCol f false p.1 p.2 : ℤ) - (m : ℤ))]
    · simp only [hsp, ite_false]; positivity
  -- Sum hid over all p ∈ orderedPairs b:
  rw [rectCount_eq_sum_kCol_choose]
  push_cast
  rw [Finset.mul_sum, Finset.sum_congr rfl hid]
  have hsum_split : ∑ p ∈ orderedPairs b,
      (2 * (m : ℤ) * ((m : ℤ) - 1) +
       (2 * (m : ℤ) - 1) * (((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ)) - 2 * (m : ℤ)) +
       (((kCol f true p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 + ((kCol f false p.1 p.2 : ℤ) - (m : ℤ)) ^ 2)) =
      2 * (m : ℤ) * ((m : ℤ) - 1) * (b.choose 2 : ℤ) +
      (2 * (m : ℤ) - 1) * ((∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ))) -
                           2 * (m : ℤ) * (b.choose 2 : ℤ)) +
      ∑ p ∈ orderedPairs b, (((kCol f true p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 +
                              ((kCol f false p.1 p.2 : ℤ) - (m : ℤ)) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, card_orderedPairs, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, card_orderedPairs, nsmul_eq_mul]
    ring
  rw [hsum_split]
  have hS : (a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) ≤
      ∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2 : ℤ) + (kCol f false p.1 p.2 : ℤ)) := by
    exact_mod_cast sum_kCol_ge f
  have hsum_sq : (samePar.card : ℤ) ≤
      ∑ p ∈ orderedPairs b, (((kCol f true p.1 p.2 : ℤ) - (m : ℤ)) ^ 2 +
                              ((kCol f false p.1 p.2 : ℤ) - (m : ℤ)) ^ 2) := by
    have hle := Finset.sum_le_sum hsq_ge
    have hfilter : ∑ p ∈ orderedPairs b, (if p ∈ samePar then (1 : ℤ) else 0) = (samePar.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (orderedPairs b).filter (fun p => p ∈ samePar) = samePar := by
        ext p; simp [samePar]
      rw [hsub]
    linarith
  have hsame_z : (((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) ≤ (samePar.card : ℤ) := by
    exact_mod_cast hsame_ge
  have hm_pos : (0 : ℤ) ≤ 2 * (m : ℤ) - 1 := by omega
  have hterm2 : (2 * (m : ℤ) - 1) * ((a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) -
      2 * (m : ℤ) * (b.choose 2 : ℤ)) ≤
      (2 * (m : ℤ) - 1) * ((∑ p ∈ orderedPairs b, ((kCol f true p.1 p.2 : ℤ) +
        (kCol f false p.1 p.2 : ℤ))) - 2 * (m : ℤ) * (b.choose 2 : ℤ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hm_pos
  linarith

/-- **Main Parity-Sharpened Infinite Family Theorem (`n = 4m + 1`)**:
For every `m : ℕ`, every 2-coloring of `[4m + 1] × [4m + 1]` has at least
`2m²(m - 1)(4m + 1) + 2m²` monochromatic rectangles (strictly beating plain
convexity by `+2m²` for every `m ≥ 1`). -/
theorem parity_bound_4m_add_1 (m : ℕ) (f : Coloring2D (4 * m + 1) (4 * m + 1)) :
    2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 ≤ rectCount f := by
  cases m with
  | zero => simp
  | succ k =>
    let m := k + 1
    have h := parity_sharpened_bound_int (a := 4 * m + 1) (b := 4 * m + 1)
      (by omega) m (by omega) f
    have hdiv : (4 * m + 1) / 2 = 2 * m := by omega
    have hsub : 4 * m + 1 - 2 * m = 2 * m + 1 := by omega
    have hc1 : (2 * m).choose 2 + (2 * m + 1).choose 2 = 4 * m ^ 2 := by
      have ha : 2 * (2 * m).choose 2 = (2 * m) * (2 * m - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
      have hb : 2 * (2 * m + 1).choose 2 = (2 * m + 1) * (2 * m) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
      have h2m : 1 ≤ 2 * m := by omega
      zify [h2m] at ha hb ⊢
      nlinarith
    have hc2 : (4 * m + 1).choose 2 = 2 * m * (4 * m + 1) := by
      have ha : 2 * (4 * m + 1).choose 2 = (4 * m + 1) * (4 * m) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
      have hring : (4 * m + 1) * (4 * m) = 2 * (2 * m * (4 * m + 1)) := by ring
      omega
    have hc1z : (((2 * m).choose 2 : ℤ) + ((2 * m + 1).choose 2 : ℤ)) = 4 * (m : ℤ) ^ 2 := by
      exact_mod_cast hc1
    have hc2z : (((4 * m + 1).choose 2 : ℤ)) = 2 * (m : ℤ) * (4 * (m : ℤ) + 1) := by
      exact_mod_cast hc2
    rw [hdiv, hsub] at h
    rw [hc1z, hc2z] at h
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have h4m : ((4 * m + 1 : ℕ) : ℤ) = 4 * (m : ℤ) + 1 := by push_cast; ring
    rw [h4m] at h
    have hz_goal : (2 * (m : ℤ) ^ 2 * ((m : ℤ) - 1) * (4 * (m : ℤ) + 1) + 2 * (m : ℤ) ^ 2) ≤
        (rectCount f : ℤ) := by
      nlinarith
    have hcast : ((2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 : ℕ) : ℤ) ≤ (rectCount f : ℤ) := by
      push_cast [hm1]; linarith
    have hnat : 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 ≤ rectCount f := by
      exact_mod_cast hcast
    exact hnat

theorem rho_4m_add_1_ge (m : ℕ) :
    2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 ≤ rho (4 * m + 1) (4 * m + 1) :=
  le_rho (parity_bound_4m_add_1 m)

/-! ### Immediate Flagship Corollaries -/

theorem rho_5_5_ge : 2 ≤ rho 5 5 := by simpa using rho_4m_add_1_ge 1
theorem rho_9_9_ge : 80 ≤ rho 9 9 := by simpa using rho_4m_add_1_ge 2
theorem rho_13_13_ge : 486 ≤ rho 13 13 := by simpa using rho_4m_add_1_ge 3
theorem rho_17_17_ge : 1664 ≤ rho 17 17 := by simpa using rho_4m_add_1_ge 4
theorem rho_21_21_ge : 4250 ≤ rho 21 21 := by simpa using rho_4m_add_1_ge 5

/-- **50× Improvement of Alm & Miller Corollary 7.7**: `m(21) ≥ 1050` (up from `21`). -/
theorem mCube_21_ge_1050 : 1050 ≤ mCube 21 := by
  refine le_mCube (fun f => ?_)
  have h1 := layer_box_bound f
  have h2 := rho_21_21_ge
  have h3 : 2 * (21 : ℕ).choose 2 * (21 : ℕ).choose 2 = 88200 := by decide
  rw [h3] at h1
  have h4 : 21 * 4250 ≤ 21 * rho 21 21 := Nat.mul_le_mul_left 21 h2
  omega

/-- Parity-sharpened bound on `[7] × [9]`: `ρ(7, 9) ≥ 42` (beating plain convexity `40`). -/
theorem rho_7_9_ge : 42 ≤ rho 7 9 := by
  rw [rho_comm]
  refine le_rho (fun f => ?_)
  have h := parity_sharpened_bound_int (a := 9) (b := 7) (by decide) 2 (by decide) f
  norm_num [Nat.choose] at h
  omega

/-- Helper to convert a `plain_convex_bound_int` into a `rho a b` lower bound. -/
private lemma rho_ge_of_plain {a b : ℕ} (q : ℤ) (k : ℕ)
    (hk : 2 * (k : ℤ) ≤ 2 * q * (a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) -
                        2 * (b.choose 2 : ℤ) * q * (q + 1)) :
    k ≤ rho a b := by
  refine le_rho (fun f => ?_)
  have h := plain_convex_bound_int f q
  omega

/-! ### All 18 Improved `[AM2026, Table 1]` Upper Bounds (`7 ≤ a ≤ b ≤ 12`, `b ≥ 9`) -/

theorem rho_7_10_ge : 54 ≤ rho 7 10 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 54 (by decide)
theorem rho_7_11_ge : 72 ≤ rho 7 11 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 72 (by decide)
theorem rho_7_12_ge : 90 ≤ rho 7 12 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 90 (by decide)
theorem rho_8_9_ge : 56 ≤ rho 8 9 := rho_ge_of_plain 1 56 (by decide)
theorem rho_8_10_ge : 72 ≤ rho 8 10 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 72 (by decide)
theorem rho_8_11_ge : 96 ≤ rho 8 11 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 96 (by decide)
theorem rho_8_12_ge : 120 ≤ rho 8 12 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 120 (by decide)
theorem rho_9_10_ge : 104 ≤ rho 9 10 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 104 (by decide)
theorem rho_9_11_ge : 136 ≤ rho 9 11 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 136 (by decide)
theorem rho_9_12_ge : 168 ≤ rho 9 12 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 168 (by decide)
theorem rho_10_10_ge : 130 ≤ rho 10 10 := rho_ge_of_plain 2 130 (by decide)
theorem rho_10_11_ge : 170 ≤ rho 10 11 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 170 (by decide)
theorem rho_10_12_ge : 210 ≤ rho 10 12 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 210 (by decide)
theorem rho_11_11_ge : 220 ≤ rho 11 11 := rho_ge_of_plain 2 220 (by decide)
theorem rho_11_12_ge : 270 ≤ rho 11 12 := by
  rw [rho_comm]; exact rho_ge_of_plain 2 270 (by decide)
theorem rho_12_12_ge : 324 ≤ rho 12 12 := rho_ge_of_plain 2 324 (by decide)
theorem rho_14_14_ge : 672 ≤ rho 14 14 := rho_ge_of_plain 3 672 (by decide)

/-! ### Additional Lower Bounds for Alm & Miller Table 3 and Table 4 -/

theorem rho_5_8_ge : 12 ≤ rho 5 8 := by
  rw [rho_comm]; exact rho_ge_of_plain 1 12 (by decide)
theorem rho_6_7_ge : 12 ≤ rho 6 7 := rho_ge_of_plain 1 12 (by decide)
theorem rho_6_8_ge : 18 ≤ rho 6 8 := by
  rw [rho_comm]; exact rho_ge_of_plain 1 18 (by decide)
theorem rho_7_8_ge : 30 ≤ rho 7 8 := by
  rw [rho_comm]; exact rho_ge_of_plain 1 30 (by decide)
theorem rho_8_8_ge : 40 ≤ rho 8 8 := rho_ge_of_plain 1 40 (by decide)

theorem rho_16_16_ge : 1248 ≤ rho 16 16 := rho_ge_of_plain 3 1248 (by decide)
theorem rho_18_18_ge : 2124 ≤ rho 18 18 := rho_ge_of_plain 4 2124 (by decide)
theorem rho_20_20_ge : 3400 ≤ rho 20 20 := rho_ge_of_plain 4 3400 (by decide)

/-- Helper: layer bound `c ≤ L` from `r ≤ rho a b` and `(L + 1) * r > 2 * C(a, 2) * C(b, 2)`. -/
lemma layer_le_of_rho_ge {a b c r L : ℕ} (f : Coloring3D a b c) (hf : IsBoxFree f)
    (hr : r ≤ rho a b) (hL : 2 * a.choose 2 * b.choose 2 < (L + 1) * r) : c ≤ L := by
  have hb := layer_bound_of_isBoxFree f hf
  have h1 : c * r ≤ c * rho a b := Nat.mul_le_mul_left c hr
  by_contra hgt
  push Not at hgt
  have h2 : (L + 1) * r ≤ c * r := Nat.mul_le_mul_right r hgt
  omega

/-- Flagship Table 1 parity improvement: `N(9, 9) ≤ 32` (down from `36`; plain convexity gave `36`). -/
theorem N_9_9_le_32 {c : ℕ} (f : Coloring3D 9 9 c) (hf : IsBoxFree f) : c ≤ 32 :=
  layer_le_of_rho_ge f hf rho_9_9_ge (by decide)

/-- Flagship Table 1 parity improvement: `N(7, 9) ≤ 36` (down from `39`; plain convexity gave `37`). -/
theorem N_7_9_le_36 {c : ℕ} (f : Coloring3D 7 9 c) (hf : IsBoxFree f) : c ≤ 36 :=
  layer_le_of_rho_ge f hf rho_7_9_ge (by decide)

/-- Remaining 16 plain-convexity upper bounds improving `[AM2026, Table 1]`
(`7 ≤ a ≤ b ≤ 12`, `b ≥ 9`; matching Genkin 2026, v1, Table 2). -/
theorem N_7_10_le_35 {c : ℕ} (f : Coloring3D 7 10 c) (hf : IsBoxFree f) : c ≤ 35 :=
  layer_le_of_rho_ge f hf rho_7_10_ge (by decide)
theorem N_7_11_le_32 {c : ℕ} (f : Coloring3D 7 11 c) (hf : IsBoxFree f) : c ≤ 32 :=
  layer_le_of_rho_ge f hf rho_7_11_ge (by decide)
theorem N_7_12_le_30 {c : ℕ} (f : Coloring3D 7 12 c) (hf : IsBoxFree f) : c ≤ 30 :=
  layer_le_of_rho_ge f hf rho_7_12_ge (by decide)
theorem N_8_9_le_36 {c : ℕ} (f : Coloring3D 8 9 c) (hf : IsBoxFree f) : c ≤ 36 :=
  layer_le_of_rho_ge f hf rho_8_9_ge (by decide)
theorem N_8_10_le_35 {c : ℕ} (f : Coloring3D 8 10 c) (hf : IsBoxFree f) : c ≤ 35 :=
  layer_le_of_rho_ge f hf rho_8_10_ge (by decide)
theorem N_8_11_le_32 {c : ℕ} (f : Coloring3D 8 11 c) (hf : IsBoxFree f) : c ≤ 32 :=
  layer_le_of_rho_ge f hf rho_8_11_ge (by decide)
theorem N_8_12_le_30 {c : ℕ} (f : Coloring3D 8 12 c) (hf : IsBoxFree f) : c ≤ 30 :=
  layer_le_of_rho_ge f hf rho_8_12_ge (by decide)
theorem N_9_10_le_31 {c : ℕ} (f : Coloring3D 9 10 c) (hf : IsBoxFree f) : c ≤ 31 :=
  layer_le_of_rho_ge f hf rho_9_10_ge (by decide)
theorem N_9_11_le_29 {c : ℕ} (f : Coloring3D 9 11 c) (hf : IsBoxFree f) : c ≤ 29 :=
  layer_le_of_rho_ge f hf rho_9_11_ge (by decide)
theorem N_9_12_le_28 {c : ℕ} (f : Coloring3D 9 12 c) (hf : IsBoxFree f) : c ≤ 28 :=
  layer_le_of_rho_ge f hf rho_9_12_ge (by decide)
theorem N_10_10_le_31 {c : ℕ} (f : Coloring3D 10 10 c) (hf : IsBoxFree f) : c ≤ 31 :=
  layer_le_of_rho_ge f hf rho_10_10_ge (by decide)
theorem N_10_11_le_29 {c : ℕ} (f : Coloring3D 10 11 c) (hf : IsBoxFree f) : c ≤ 29 :=
  layer_le_of_rho_ge f hf rho_10_11_ge (by decide)
theorem N_10_12_le_28 {c : ℕ} (f : Coloring3D 10 12 c) (hf : IsBoxFree f) : c ≤ 28 :=
  layer_le_of_rho_ge f hf rho_10_12_ge (by decide)
theorem N_11_11_le_27 {c : ℕ} (f : Coloring3D 11 11 c) (hf : IsBoxFree f) : c ≤ 27 :=
  layer_le_of_rho_ge f hf rho_11_11_ge (by decide)
theorem N_11_12_le_26 {c : ℕ} (f : Coloring3D 11 12 c) (hf : IsBoxFree f) : c ≤ 26 :=
  layer_le_of_rho_ge f hf rho_11_12_ge (by decide)
theorem N_12_12_le_26 {c : ℕ} (f : Coloring3D 12 12 c) (hf : IsBoxFree f) : c ≤ 26 :=
  layer_le_of_rho_ge f hf rho_12_12_ge (by decide)

/-- Re-verification of the five Alm & Miller Table 3 upper bounds appearing in Theorem 6.2. -/
theorem N_5_8_le_46 {c : ℕ} (f : Coloring3D 5 8 c) (hf : IsBoxFree f) : c ≤ 46 :=
  layer_le_of_rho_ge f hf rho_5_8_ge (by decide)
theorem N_6_7_le_52 {c : ℕ} (f : Coloring3D 6 7 c) (hf : IsBoxFree f) : c ≤ 52 :=
  layer_le_of_rho_ge f hf rho_6_7_ge (by decide)
theorem N_6_8_le_46 {c : ℕ} (f : Coloring3D 6 8 c) (hf : IsBoxFree f) : c ≤ 46 :=
  layer_le_of_rho_ge f hf rho_6_8_ge (by decide)
theorem N_7_8_le_39 {c : ℕ} (f : Coloring3D 7 8 c) (hf : IsBoxFree f) : c ≤ 39 :=
  layer_le_of_rho_ge f hf rho_7_8_ge (by decide)
theorem N_8_8_le_39 {c : ℕ} (f : Coloring3D 8 8 c) (hf : IsBoxFree f) : c ≤ 39 :=
  layer_le_of_rho_ge f hf rho_8_8_ge (by decide)

end BoxFree
