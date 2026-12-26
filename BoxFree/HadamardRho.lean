import BoxFree.ParityBound
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp

/-!
# Two Infinite Exact Families for `ρ(n, n)` (Alm & Miller Problem 4)

We prove two infinite exact closed-form families for the diagonal rectangle parameter
`ρ(n, n)` (OEIS A399620), completely characterizing infinitely many cases where the
convexity bound IS sharp and infinitely many cases where it FAILS and our
parity-sharpened bound IS sharp:

1. **Family I (`n = 4m - 1`, Hadamard Designs — Convexity IS Sharp)**:
   - For every `m ≥ 1`, `ρ(4m - 1, 4m - 1) ≥ C(4m - 1, 2) * (m - 1)²`.
   - Equality holds whenever a symmetric `(4m - 1, 2m - 1, m - 1)` design exists.
   - In particular, via Paley quadratic residues over `GaloisField p k`, equality holds
     for **every prime power `q = 4m - 1`** (`q = 3, 7, 11, 19, 23, 27, 31, ...`),
     plus Sylvester/Hadamard for `n = 15`, giving exact `ρ(19, 19) = 2736` (improving
     Alm & Miller Table 4's empirical `2820`).

2. **Family II (`n = 4m + 1`, Conference / Paley Graphs — Parity-Sharpened Bound IS Sharp)**:
   - By `ParityBound.rho_4m_add_1_ge`, for every `m ≥ 1`,
     `ρ(4m + 1, 4m + 1) ≥ 2m²(m - 1)(4m + 1) + 2m²`, strictly beating plain convexity by `+2m²`.
   - Equality holds for **every** conference graph `srg(4m + 1, 2m, m - 1, m)` with ANY
     `2m`- or `(2m + 1)`-element subset of diagonal entries set to `true`!
   - In particular, via Paley graphs over `GaloisField p k`, equality holds for
     **every prime power `q = 4m + 1`** (`q = 5, 9, 13, 17, 25, 29, 37, ...`), giving
     exact `ρ(5, 5) = 2`, `ρ(9, 9) = 80`, `ρ(13, 13) = 486`, `ρ(17, 17) = 1664`
     (improving Table 4's empirical `1711`), `ρ(25, 25) = 9072`, `ρ(29, 29) = 17150`, ...
-/

namespace BoxFree

/-! ### Part 1: General Hadamard Design Exact Theorem (`n = 4m - 1`) -/

/-- Plain convexity lower bound for `n = 4m - 1`: `C(4m - 1, 2) * (m - 1)² ≤ ρ(4m - 1, 4m - 1)`. -/
theorem rho_4m_sub_1_ge (m : ℕ) (hm : 1 ≤ m) :
    (4 * m - 1).choose 2 * (m - 1) ^ 2 ≤ rho (4 * m - 1) (4 * m - 1) := by
  refine le_rho (fun f => ?_)
  have h := plain_convex_bound_int f ((m : ℤ) - 1)
  have hdiv : (4 * m - 1) / 2 = 2 * m - 1 := by omega
  have hsub : (4 * m - 1) - (2 * m - 1) = 2 * m := by omega
  have h2c : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := fun n => by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hc1 : (2 * m - 1).choose 2 + (2 * m).choose 2 = (2 * m - 1) ^ 2 := by
    have ha := h2c (2 * m - 1)
    have hb := h2c (2 * m)
    have h2m : 1 ≤ 2 * m := by omega
    have h2m1 : 1 ≤ 2 * m - 1 := by omega
    zify [h2m, h2m1] at ha hb ⊢
    nlinarith
  have hc2 : (4 * m - 1).choose 2 = (4 * m - 1) * (2 * m - 1) := by
    have ha := h2c (4 * m - 1)
    have h4m : 1 ≤ 4 * m - 1 := by omega
    have h4m2 : 4 * m - 1 - 1 = 2 * (2 * m - 1) := by omega
    rw [h4m2] at ha
    have : (4 * m - 1) * (2 * (2 * m - 1)) = 2 * ((4 * m - 1) * (2 * m - 1)) := by ring
    omega
  rw [hdiv, hsub] at h
  have hc1z : (((2 * m - 1).choose 2 : ℤ) + ((2 * m).choose 2 : ℤ)) = (2 * (m : ℤ) - 1) ^ 2 := by
    have : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
    rw [← this]; exact_mod_cast hc1
  have hc2z : (((4 * m - 1).choose 2 : ℤ)) = (4 * (m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
    have h1 : ((4 * m - 1 : ℕ) : ℤ) = 4 * (m : ℤ) - 1 := by omega
    have h2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
    rw [← h1, ← h2]; exact_mod_cast hc2
  have h4mz : ((4 * m - 1 : ℕ) : ℤ) = 4 * (m : ℤ) - 1 := by omega
  rw [hc1z, hc2z, h4mz] at h
  have hgoalz : ((4 * (m : ℤ) - 1) * (2 * (m : ℤ) - 1)) * ((m : ℤ) - 1) ^ 2 ≤ (rectCount f : ℤ) := by
    nlinarith
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hcast : (((4 * m - 1).choose 2 * (m - 1) ^ 2 : ℕ) : ℤ) ≤ (rectCount f : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hc2z, hm1]; linarith
  exact_mod_cast hcast

/-- If `f` is the incidence matrix of a symmetric `(4m - 1, 2m - 1, m - 1)` design
(every pair of columns has `k_R = m - 1` and `k_B = m`), then
`ρ(4m - 1, 4m - 1) = C(4m - 1, 2) * (m - 1)²` exactly! -/
theorem rho_4m_sub_1_eq_of_design (m : ℕ) (hm : 1 ≤ m)
    (f : Coloring2D (4 * m - 1) (4 * m - 1))
    (hdes : ∀ j₁ j₂ : Fin (4 * m - 1), j₁ < j₂ →
      kCol f true j₁ j₂ = m - 1 ∧ kCol f false j₁ j₂ = m) :
    rho (4 * m - 1) (4 * m - 1) = (4 * m - 1).choose 2 * (m - 1) ^ 2 := by
  apply le_antisymm
  · calc rho (4 * m - 1) (4 * m - 1) ≤ rectCount f := rho_le f
      _ = (4 * m - 1).choose 2 * (m - 1) ^ 2 := by
        rw [rectCount_eq_sum_kCol_choose]
        have hterm : ∀ p ∈ orderedPairs (4 * m - 1),
            (kCol f true p.1 p.2).choose 2 + (kCol f false p.1 p.2).choose 2 = (m - 1) ^ 2 := by
          intro p hp
          simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hdes p.1 p.2 hp with ⟨h1, h2⟩
          rw [h1, h2]
          have h2c : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := fun n => by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
          cases m with
          | zero => omega
          | succ k =>
            cases k with
            | zero => simp
            | succ r =>
              have ha := h2c (r + 1)
              have hb := h2c (r + 2)
              have hsub : r + 2 - 1 = r + 1 := by omega
              have hsub2 : r + 1 + 1 - 1 = r + 1 := by omega
              rw [Nat.add_sub_cancel] at ha; rw [hsub] at hb
              rw [hsub2]
              change (r + 1).choose 2 + (r + 2).choose 2 = (r + 1) ^ 2
              zify at ha hb ⊢; nlinarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_orderedPairs, smul_eq_mul]
  · exact rho_4m_sub_1_ge m hm

/-! ### Part 2: General Conference / Strongly Regular Graph Exact Theorem (`n = 4m + 1`) -/

private lemma srg_pair_rect_contrib (m : ℕ) (hm : 1 ≤ m)
    (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m)
    (hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1)
    (hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m)
    (D : Fin (4 * m + 1) → Bool) (j₁ j₂ : Fin (4 * m + 1)) (hne : j₁ ≠ j₂) :
    let f : Coloring2D (4 * m + 1) (4 * m + 1) := fun i j => if i = j then D i else adj i j
    (kCol f true j₁ j₂).choose 2 + (kCol f false j₁ j₂).choose 2 =
    if D j₁ ≠ D j₂ then m * (m - 1)
    else if (D j₁ = true ∧ adj j₁ j₂ = true) ∨ (D j₁ = false ∧ adj j₁ j₂ = false)
      then m ^ 2
      else (m - 1) ^ 2 := by
  intro f
  -- Count over i ∉ {j₁, j₂}: common neighbors N11, common non-neighbors N00
  let rest : Finset (Fin (4 * m + 1)) := Finset.univ.erase j₁ |>.erase j₂
  have hrest_card : rest.card = 4 * m - 1 := by
    have h1 : j₂ ∈ (Finset.univ : Finset (Fin (4 * m + 1))).erase j₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    omega
  let N11 := rest.filter (fun w => adj w j₁ = true ∧ adj w j₂ = true)
  let N10 := rest.filter (fun w => adj w j₁ = true ∧ adj w j₂ = false)
  let N01 := rest.filter (fun w => adj w j₁ = false ∧ adj w j₂ = true)
  let N00 := rest.filter (fun w => adj w j₁ = false ∧ adj w j₂ = false)
  have hpart : N11.card + N10.card + N01.card + N00.card = rest.card := by
    have hA : (rest.filter (fun w => adj w j₁ = true)).card = N11.card + N10.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [N11, N10, Finset.mem_union, Finset.mem_filter]
        cases adj w j₂ <;> simp
      · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.2] at h2; cases h2.2
    have hB : (rest.filter (fun w => adj w j₁ = false)).card = N01.card + N00.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [N01, N00, Finset.mem_union, Finset.mem_filter]
        cases adj w j₂ <;> simp
      · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.2] at h2; cases h2.2
    have hC : (rest.filter (fun w => adj w j₁ = true)).card +
              (rest.filter (fun w => adj w j₁ = false)).card = rest.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]
        cases adj w j₁ <;> simp
      · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; cases h2
    omega
  -- Direct degree of j₁ in rest:
  have hd1 : N11.card + N10.card = if adj j₁ j₂ = true then 2 * m - 1 else 2 * m := by
    have hA : (rest.filter (fun w => adj w j₁ = true)).card = N11.card + N10.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [N11, N10, Finset.mem_union, Finset.mem_filter]
        cases adj w j₂ <;> simp
      · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.2] at h2; cases h2.2
    rw [← hA]
    have hall : (Finset.univ.filter (fun w => adj w j₁ = true)).card = 2 * m := by
      have : Finset.univ.filter (fun w => adj w j₁ = true) =
             Finset.univ.filter (fun w => adj j₁ w = true) := by
        ext w; simp [hsym]
      rw [this]; exact hreg j₁
    have hdiff : Finset.univ.filter (fun w => adj w j₁ = true) =
        (if adj j₁ j₂ = true then insert j₂ (rest.filter (fun w => adj w j₁ = true))
         else rest.filter (fun w => adj w j₁ = true)) := by
      ext w
      by_cases had : adj j₁ j₂ = true
      · simp only [had, ite_true, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, rest, Finset.mem_erase]
        constructor
        · intro hw
          by_cases h2 : w = j₂
          · left; exact h2
          · right
            have h1 : w ≠ j₁ := by intro heq; subst heq; rw [hirr] at hw; cases hw
            exact ⟨⟨h2, h1, trivial⟩, hw⟩
        · rintro (rfl | ⟨_, hw⟩); rw [hsym]; exact had; exact hw
      · simp only [had, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, rest, Finset.mem_erase]
        constructor
        · intro hw
          have h1 : w ≠ j₁ := by intro heq; subst heq; rw [hirr] at hw; cases hw
          have h2 : w ≠ j₂ := by intro heq; subst heq; rw [hsym] at hw; exact had hw
          exact ⟨⟨h2, h1, trivial⟩, hw⟩
        · exact fun h => h.2
    by_cases had : adj j₁ j₂ = true
    · simp only [had, ite_true] at hdiff ⊢
      have hnot : j₂ ∉ rest.filter (fun w => adj w j₁ = true) := by
        simp [rest]
      rw [hdiff, Finset.card_insert_of_notMem hnot] at hall
      omega
    · simp only [had] at hdiff ⊢
      rw [hdiff] at hall; exact hall
  have hd2 : N11.card + N01.card = if adj j₁ j₂ = true then 2 * m - 1 else 2 * m := by
    have hA : (rest.filter (fun w => adj w j₂ = true)).card = N11.card + N01.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [N11, N01, Finset.mem_union, Finset.mem_filter]
        cases adj w j₁ <;> simp
      · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.1] at h2; cases h2.1
    rw [← hA]
    have hall : (Finset.univ.filter (fun w => adj w j₂ = true)).card = 2 * m := by
      have : Finset.univ.filter (fun w => adj w j₂ = true) =
             Finset.univ.filter (fun w => adj j₂ w = true) := by
        ext w; simp [hsym]
      rw [this]; exact hreg j₂
    have hdiff : Finset.univ.filter (fun w => adj w j₂ = true) =
        (if adj j₁ j₂ = true then insert j₁ (rest.filter (fun w => adj w j₂ = true))
         else rest.filter (fun w => adj w j₂ = true)) := by
      ext w
      by_cases had : adj j₁ j₂ = true
      · simp only [had, ite_true, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, rest, Finset.mem_erase]
        constructor
        · intro hw
          by_cases h1 : w = j₁
          · left; exact h1
          · right
            have h2 : w ≠ j₂ := by intro heq; subst heq; rw [hirr] at hw; cases hw
            exact ⟨⟨h2, h1, trivial⟩, hw⟩
        · rintro (rfl | ⟨_, hw⟩); exact had; exact hw
      · simp only [had, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, rest, Finset.mem_erase]
        constructor
        · intro hw
          have h2 : w ≠ j₂ := by intro heq; subst heq; rw [hirr] at hw; cases hw
          have h1 : w ≠ j₁ := by intro heq; subst heq; exact had hw
          exact ⟨⟨h2, h1, trivial⟩, hw⟩
        · exact fun h => h.2
    by_cases had : adj j₁ j₂ = true
    · simp only [had, ite_true] at hdiff ⊢
      have hnot : j₁ ∉ rest.filter (fun w => adj w j₂ = true) := by simp [rest]
      rw [hdiff, Finset.card_insert_of_notMem hnot] at hall; omega
    · simp only [had] at hdiff ⊢
      rw [hdiff] at hall; exact hall
  have hN11 : N11.card = if adj j₁ j₂ = true then m - 1 else m := by
    have heq : N11 = Finset.univ.filter (fun w => adj j₁ w = true ∧ adj j₂ w = true) := by
      ext w
      simp only [N11, rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · intro ⟨_, h1, h2⟩; rw [hsym] at h1 h2; exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        have hw1 : w ≠ j₁ := by intro he; subst he; rw [hirr] at h1; cases h1
        have hw2 : w ≠ j₂ := by intro he; subst he; rw [hirr] at h2; cases h2
        exact ⟨⟨hw2, hw1, trivial⟩, by rw [hsym]; exact h1, by rw [hsym]; exact h2⟩
    rw [heq]
    cases had : adj j₁ j₂
    · simp [hmu j₁ j₂ hne had]
    · simp [hlam j₁ j₂ hne had]
  -- Express kCol f true/false j₁ j₂ in terms of N11/N00 + rows j₁, j₂!
  have hkSplit : ∀ col : Bool,
      kCol f col j₁ j₂ =
      (rest.filter (fun w => adj w j₁ = col ∧ adj w j₂ = col)).card +
      (if D j₁ = col ∧ adj j₁ j₂ = col then 1 else 0) +
      (if adj j₂ j₁ = col ∧ D j₂ = col then 1 else 0) := by
    intro col
    unfold kCol
    have huniv : (Finset.univ : Finset (Fin (4 * m + 1))) = insert j₁ (insert j₂ rest) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_erase, true_iff]
      tauto
    have hj1_not : j₁ ∉ insert j₂ rest := by simp [rest, hne]
    have hj2_not : j₂ ∉ rest := by simp [rest]
    rw [huniv]; simp_rw [Finset.filter_insert]
    have hf1 : (f j₁ j₁ = col ∧ f j₁ j₂ = col) ↔ (D j₁ = col ∧ adj j₁ j₂ = col) := by
      simp [f, hne]
    have hf2 : (f j₂ j₁ = col ∧ f j₂ j₂ = col) ↔ (adj j₂ j₁ = col ∧ D j₂ = col) := by
      simp [f, hne.symm]
    have hrest_eq : rest.filter (fun i => f i j₁ = col ∧ f i j₂ = col) =
                    rest.filter (fun w => adj w j₁ = col ∧ adj w j₂ = col) := by
      refine Finset.filter_congr (fun w hw => ?_)
      simp only [rest, Finset.mem_erase] at hw
      simp [f, hw.1, hw.2.1]
    rw [hrest_eq]
    have hnot1 : j₁ ∉ rest.filter (fun w => adj w j₁ = col ∧ adj w j₂ = col) := by simp [rest]
    have hnot2 : j₂ ∉ rest.filter (fun w => adj w j₁ = col ∧ adj w j₂ = col) := by simp [rest]
    by_cases h1 : D j₁ = col ∧ adj j₁ j₂ = col <;>
    by_cases h2 : adj j₂ j₁ = col ∧ D j₂ = col
    · have f1 := hf1.mpr h1; have f2 := hf2.mpr h2
      simp only [f1, f2, h1, h2, and_self, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hne, hnot1]),
          Finset.card_insert_of_notMem hnot2]
    · have f1 := hf1.mpr h1; have f2 := mt hf2.mp h2
      simp only [f1, f2, h1, h2, and_self, ↓reduceIte, add_zero]
      rw [Finset.card_insert_of_notMem hnot1]
    · have f1 := mt hf1.mp h1; have f2 := hf2.mpr h2
      simp only [f1, f2, h1, h2, and_self, ↓reduceIte, add_zero]
      rw [Finset.card_insert_of_notMem hnot2]
    · have f1 := mt hf1.mp h1; have f2 := mt hf2.mp h2
      simp only [f1, f2, h1, h2, ↓reduceIte, add_zero]
  have hkt := hkSplit true
  have hkf := hkSplit false
  change kCol f true j₁ j₂ = N11.card + _ + _ at hkt
  change kCol f false j₁ j₂ = N00.card + _ + _ at hkf
  rw [hsym j₂ j₁] at hkt hkf
  -- Arithmetic helper for choose 2 identities
  have hch_mm : m.choose 2 + m.choose 2 = m * (m - 1) := by
    have := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    rw [← Nat.choose_two_right] at this; omega
  have hch_m_mp1 : m.choose 2 + (m + 1).choose 2 = m ^ 2 := by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    rw [← Nat.choose_two_right] at h1 h2
    simp only [Nat.add_sub_cancel] at h2
    zify [hm] at h1 h2 ⊢; nlinarith
  have hch_mm1_m : (m - 1).choose 2 + m.choose 2 = (m - 1) ^ 2 := by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (m - 1)).two_dvd
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    rw [← Nat.choose_two_right] at h1 h2
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel] at h1 h2 ⊢
        zify at h1 h2 ⊢; nlinarith
  cases had : adj j₁ j₂ <;> cases hd_1 : D j₁ <;> cases hd_2 : D j₂ <;>
  · simp only [had, hd_1, hd_2, ite_true, ite_false, ne_eq, not_true_eq_false,
      not_false_eq_true, and_true, and_false, or_true, or_false,
      Bool.false_eq_true, Bool.true_eq_false] at hkt hkf hd1 hd2 hN11 ⊢
    first
    | (rw [show kCol f true j₁ j₂ = m by omega, show kCol f false j₁ j₂ = m by omega]; exact hch_mm)
    | (rw [show kCol f true j₁ j₂ = m + 1 by omega, show kCol f false j₁ j₂ = m by omega, add_comm]; exact hch_m_mp1)
    | (rw [show kCol f true j₁ j₂ = m by omega, show kCol f false j₁ j₂ = m + 1 by omega]; exact hch_m_mp1)
    | (rw [show kCol f true j₁ j₂ = m - 1 by omega, show kCol f false j₁ j₂ = m by omega]; exact hch_mm1_m)
    | (rw [show kCol f true j₁ j₂ = m by omega, show kCol f false j₁ j₂ = m - 1 by omega, add_comm]; exact hch_mm1_m)

/-- **Conference-Graph Exact Rectangle Count**: Let `adj` be any `srg(4m + 1, 2m, m - 1, m)` graph
and `D` be any subset of `2m` vertices. Setting the diagonal of `adj` to `D` produces a
`(4m + 1) × (4m + 1)` coloring with EXACTLY `2m²(m - 1)(4m + 1) + 2m²` monochromatic
rectangles (independent of the choice of `D`). -/
theorem rectCount_conferenceMatrix (m : ℕ) (hm : 1 ≤ m)
    (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m)
    (hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1)
    (hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m)
    (D : Fin (4 * m + 1) → Bool)
    (hD : (Finset.univ.filter (fun u => D u = true)).card = 2 * m) :
    rectCount (fun i j : Fin (4 * m + 1) => if i = j then D i else adj i j) =
      2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 := by
  let f : Coloring2D (4 * m + 1) (4 * m + 1) := fun i j => if i = j then D i else adj i j
  change rectCount f = _
  have hpair_val := srg_pair_rect_contrib m hm adj hsym hirr hreg hlam hmu D
  -- Now sum over all p ∈ orderedPairs (4 * m + 1) using e0 = e1 + m.
  rw [rectCount_eq_sum_kCol_choose]
  have hsum_val := Finset.sum_congr (s₁ := orderedPairs (4 * m + 1)) rfl
    (fun p hp => hpair_val p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2))
  rw [hsum_val]
  -- Partition orderedPairs into: cross (D p.1 ≠ D p.2), inD_adj, inD_non, outD_adj, outD_non
  let V1 := Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = true)
  let V0 := Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = false)
  have hV1 : V1.card = 2 * m := hD
  have hV0 : V0.card = 2 * m + 1 := by
    have htot : V1.card + V0.card = 4 * m + 1 := by
      rw [← Finset.card_union_of_disjoint]
      · have : V1 ∪ V0 = Finset.univ := by
          ext u; simp only [V1, V0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases D u <;> simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro u _ h1 h2; rw [h1] at h2; cases h2
    omega
  let Pcross := (orderedPairs (4 * m + 1)).filter (fun p => D p.1 ≠ D p.2)
  let Psq := (orderedPairs (4 * m + 1)).filter
    (fun p => D p.1 = D p.2 ∧ ((D p.1 = true ∧ adj p.1 p.2 = true) ∨ (D p.1 = false ∧ adj p.1 p.2 = false)))
  let Pm1 := (orderedPairs (4 * m + 1)).filter
    (fun p => D p.1 = D p.2 ∧ ¬ ((D p.1 = true ∧ adj p.1 p.2 = true) ∨ (D p.1 = false ∧ adj p.1 p.2 = false)))
  have hsum_part : ∑ p ∈ orderedPairs (4 * m + 1),
      (if D p.1 ≠ D p.2 then m * (m - 1)
       else if (D p.1 = true ∧ adj p.1 p.2 = true) ∨ (D p.1 = false ∧ adj p.1 p.2 = false)
         then m ^ 2 else (m - 1) ^ 2) =
      Pcross.card * (m * (m - 1)) + Psq.card * m ^ 2 + Pm1.card * (m - 1) ^ 2 := by
    have hterm_eq : ∀ p ∈ orderedPairs (4 * m + 1),
        (if D p.1 ≠ D p.2 then m * (m - 1)
         else if (D p.1 = true ∧ adj p.1 p.2 = true) ∨ (D p.1 = false ∧ adj p.1 p.2 = false)
           then m ^ 2 else (m - 1) ^ 2) =
        (if p ∈ Pcross then m * (m - 1) else 0) +
        (if p ∈ Psq then m ^ 2 else 0) +
        (if p ∈ Pm1 then (m - 1) ^ 2 else 0) := by
      intro p hp
      simp only [Pcross, Psq, Pm1, Finset.mem_filter, hp, true_and]
      cases D p.1 <;> cases D p.2 <;> cases adj p.1 p.2 <;> simp
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hf1 : (orderedPairs (4 * m + 1)).filter (fun p => p ∈ Pcross) = Pcross := by
      ext p; simp [Pcross]
    have hf2 : (orderedPairs (4 * m + 1)).filter (fun p => p ∈ Psq) = Psq := by
      ext p; simp [Psq]
    have hf3 : (orderedPairs (4 * m + 1)).filter (fun p => p ∈ Pm1) = Pm1 := by
      ext p; simp [Pm1]
    rw [hf1, hf2, hf3]
  rw [hsum_part]
  -- Compute Pcross.card = 2m * (2m + 1)
  have hPcross : Pcross.card = 2 * m * (2 * m + 1) := by
    have hprod : 2 * m * (2 * m + 1) = (V1 ×ˢ V0).card := by rw [Finset.card_product, hV1, hV0]
    rw [hprod]
    refine Finset.card_bij
      (fun p _ => if D p.1 = true then p else (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Pcross, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_product]
      cases h1 : D p.1 <;> cases h2 : D p.2 <;> simp_all [V1, V0]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Pcross, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      split_ifs at heq with h1 h2 h2
      · exact heq
      · cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; dsimp only at hp₁ hp₂; omega
      · cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; dsimp only at hp₁ hp₂; omega
      · cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    · intro ⟨u, v⟩ huv
      rw [Finset.mem_product] at huv
      simp only [V1, V0, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      have hne : u ≠ v := by intro he; subst he; rw [huv.1] at huv; cases huv.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u, v), ?_, by simp [huv.1]⟩
        simp [Pcross, orderedPairs, hlt, huv.1, huv.2]
      · refine ⟨(v, u), ?_, by simp [huv.2]⟩
        simp [Pcross, orderedPairs, hgt, huv.1, huv.2]
  -- Degree-sum identity: 2 * e1 + e_cross = 2m * 2m and 2 * e0 + e_cross = 2m * (2m + 1) => e0 = e1 + m!
  let e1 := ((orderedPairs (4 * m + 1)).filter (fun p => D p.1 = true ∧ D p.2 = true ∧ adj p.1 p.2 = true)).card
  let e0 := ((orderedPairs (4 * m + 1)).filter (fun p => D p.1 = false ∧ D p.2 = false ∧ adj p.1 p.2 = true)).card
  let ec := ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
              (fun p => D p.1 = true ∧ D p.2 = false ∧ adj p.1 p.2 = true)).card
  have hdeg_sum : ∀ b : Bool,
      ∑ u ∈ Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = b),
        (Finset.univ.filter (fun v => adj u v = true)).card =
      2 * ((orderedPairs (4 * m + 1)).filter (fun p => D p.1 = b ∧ D p.2 = b ∧ adj p.1 p.2 = true)).card +
      ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
        (fun p => D p.1 = b ∧ D p.2 = !b ∧ adj p.1 p.2 = true)).card := by
    intro b
    -- Rewrite LHS as card of ordered pairs (u, v) with D u = b ∧ adj u v = true
    have hlhs : ∑ u ∈ Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = b),
        (Finset.univ.filter (fun v => adj u v = true)).card =
        ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
          (fun p => D p.1 = b ∧ adj p.1 p.2 = true)).card := by
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hdu : D u = b
      · simp only [hdu, ↓reduceIte, true_and]
      · simp only [hdu, ↓reduceIte, false_and, Finset.sum_const_zero]
    rw [hlhs]
    -- Split ordered pairs into D p.2 = b vs D p.2 = !b
    have hsp : ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
          (fun p => D p.1 = b ∧ adj p.1 p.2 = true)).card =
        ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
          (fun p => D p.1 = b ∧ D p.2 = b ∧ adj p.1 p.2 = true)).card +
        ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
          (fun p => D p.1 = b ∧ D p.2 = !b ∧ adj p.1 p.2 = true)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases D p.2 <;> cases b <;> simp
      · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1.2.1] at h2; cases b <;> cases h2.2.1
    rw [hsp]
    congr 1
    -- Ordered pairs with D p.1 = b, D p.2 = b, adj p.1 p.2 = true have card = 2 * unordered!
    let S := (orderedPairs (4 * m + 1)).filter (fun p => D p.1 = b ∧ D p.2 = b ∧ adj p.1 p.2 = true)
    have h2S : ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
          (fun p => D p.1 = b ∧ D p.2 = b ∧ adj p.1 p.2 = true)) = S ∪ S.image Prod.swap := by
      ext ⟨u, v⟩
      simp only [S, orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro ⟨h1, h2, had⟩
        have hne : u ≠ v := by intro he; subst he; rw [hirr] at had; cases had
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨hlt, h1, h2, had⟩
        · right; exact ⟨v, u, ⟨hgt, h2, h1, by rw [hsym]; exact had⟩, rfl, rfl⟩
      · rintro (⟨_, h1, h2, had⟩ | ⟨a, c, ⟨_, h1, h2, had⟩, rfl, rfl⟩)
        · exact ⟨h1, h2, had⟩
        · exact ⟨h2, h1, by rw [hsym]; exact had⟩
    rw [h2S, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Prod.swap_injective]; change S.card + S.card = 2 * S.card; omega
    · rw [Finset.disjoint_left]
      intro ⟨u, v⟩ hp1 hp2
      simp only [S, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at hp1 hp2
      rcases hp2 with ⟨a, c, ⟨hlt, _⟩, rfl, rfl⟩; omega
  have hds1 := hdeg_sum true
  have hds0 := hdeg_sum false
  simp_rw [hreg, Finset.sum_const, smul_eq_mul] at hds1 hds0
  have hec_sym : ((Finset.univ : Finset (Fin (4 * m + 1) × Fin (4 * m + 1))).filter
      (fun p => D p.1 = false ∧ D p.2 = !false ∧ adj p.1 p.2 = true)).card = ec := by
    refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_false, Prod.swap_prod_mk] at hp ⊢
      exact ⟨hp.2.1, hp.1, by rw [hsym]; exact hp.2.2⟩
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_false]
      exact ⟨hp.2.1, hp.1, by rw [hsym]; exact hp.2.2⟩
  change V1.card * (2 * m) = 2 * e1 + ec at hds1
  rw [hec_sym] at hds0
  change V0.card * (2 * m) = 2 * e0 + ec at hds0
  rw [hV1] at hds1; rw [hV0] at hds0
  have hmul_d : (2 * m + 1) * (2 * m) = (2 * m) * (2 * m) + 2 * m := by ring
  have he_diff : e0 = e1 + m := by omega
  -- Compute Psq.card = e1 + ((2m+1).choose 2 - e0) = 2m^2 and Pm1.card = 2m^2!
  have hsame_D : ∀ b : Bool,
      ((orderedPairs (4 * m + 1)).filter (fun p => D p.1 = b ∧ D p.2 = b)).card =
      ((Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = b)).card).choose 2 := by
    intro b
    let T := Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = b)
    change _ = T.card.choose 2
    rw [← Finset.card_powersetCard 2 T]
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp.1)⟩
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [T, hp.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := by rw [← heq]; simp
      have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m; ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
      have hu : D u = b := by simpa [T] using hs.1 (by simp)
      have hv : D v = b := by simpa [T] using hs.1 (by simp)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩; simp [orderedPairs, hlt, hu, hv]
      · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩; simp [orderedPairs, hgt, hu, hv]
  have hD1_tot : e1 + ((orderedPairs (4 * m + 1)).filter
      (fun p => D p.1 = true ∧ D p.2 = true ∧ adj p.1 p.2 = false)).card = (2 * m).choose 2 := by
    have htot := hsame_D true
    change _ = V1.card.choose 2 at htot; rw [hV1] at htot; rw [← htot]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
      cases adj p.1 p.2 <;> simp
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1.2.2] at h2; cases h2.2.2
  have hD0_tot : e0 + ((orderedPairs (4 * m + 1)).filter
      (fun p => D p.1 = false ∧ D p.2 = false ∧ adj p.1 p.2 = false)).card = (2 * m + 1).choose 2 := by
    have htot := hsame_D false
    change _ = V0.card.choose 2 at htot; rw [hV0] at htot; rw [← htot]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
      cases adj p.1 p.2 <;> simp
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1.2.2] at h2; cases h2.2.2
  have hPsq_eq : Psq.card = e1 + ((orderedPairs (4 * m + 1)).filter
      (fun p => D p.1 = false ∧ D p.2 = false ∧ adj p.1 p.2 = false)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Psq, Finset.mem_union, Finset.mem_filter]
      cases D p.1 <;> cases D p.2 <;> cases adj p.1 p.2 <;> simp
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1.1] at h2; cases h2.1
  have hPm1_eq : Pm1.card = ((orderedPairs (4 * m + 1)).filter
      (fun p => D p.1 = true ∧ D p.2 = true ∧ adj p.1 p.2 = false)).card + e0 := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Pm1, Finset.mem_union, Finset.mem_filter]
      cases D p.1 <;> cases D p.2 <;> cases adj p.1 p.2 <;> simp
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1.1] at h2; cases h2.1
  have hc2m : (2 * m).choose 2 = m * (2 * m - 1) := by
    have := Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * m)).two_dvd
    rw [← Nat.choose_two_right] at this
    have : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    omega
  have hc2m1 : (2 * m + 1).choose 2 = m * (2 * m + 1) := by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * m + 1)).two_dvd
    rw [← Nat.choose_two_right, Nat.add_sub_cancel] at h1
    have h2 : (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) := by ring
    omega
  have hPsq : Psq.card = 2 * m ^ 2 := by
    have h1 : 2 * m ^ 2 + m = m * (2 * m + 1) := by ring
    omega
  have hPm1 : Pm1.card = 2 * m ^ 2 := by
    have h1 : m * (2 * m - 1) + m = 2 * m ^ 2 := by
      have h2m : 1 ≤ 2 * m := by omega
      zify [h2m]; ring
    omega
  rw [hPcross, hPsq, hPm1]
  zify [hm]; ring

/-- **Main Conference-Graph Theorem (`|D| = 2m`)**: Let `adj` be any `srg(4m + 1, 2m, m - 1, m)` graph
and `D` be any subset of `2m` vertices. Then `ρ(4m + 1, 4m + 1) = 2m²(m - 1)(4m + 1) + 2m²`. -/
theorem rho_4m_add_1_eq_of_srg (m : ℕ) (hm : 1 ≤ m)
    (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m)
    (hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1)
    (hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m)
    (D : Fin (4 * m + 1) → Bool)
    (hD : (Finset.univ.filter (fun u => D u = true)).card = 2 * m) :
    rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 :=
  le_antisymm
    (le_trans (rho_le _) (le_of_eq (rectCount_conferenceMatrix m hm adj hsym hirr hreg hlam hmu D hD)))
    (rho_4m_add_1_ge m)

/-- Complementing both colors of a 2D coloring preserves its exact monochromatic rectangle count. -/
theorem rectCount_not {a b : ℕ} (f : Coloring2D a b) :
    rectCount (fun i j => !(f i j)) = rectCount f := by
  unfold rectCount
  congr 1
  apply Finset.filter_congr
  intro q _
  simp [IsMonoRect]

/-- The complement of any conference graph `srg(4m + 1, 2m, m - 1, m)` has the exact same
strongly regular parameters `srg(4m + 1, 2m, m - 1, m)` (no self-complementarity is needed). -/
lemma srg_compl (m : ℕ) (hm : 1 ≤ m)
    (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m)
    (hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1)
    (hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m) :
    let adj' : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool := fun u v => if u = v then false else !(adj u v)
    (∀ u v, adj' u v = adj' v u) ∧
    (∀ u, adj' u u = false) ∧
    (∀ u, (Finset.univ.filter (fun v => adj' u v = true)).card = 2 * m) ∧
    (∀ u v, u ≠ v → adj' u v = true →
      (Finset.univ.filter (fun w => adj' u w = true ∧ adj' v w = true)).card = m - 1) ∧
    (∀ u v, u ≠ v → adj' u v = false →
      (Finset.univ.filter (fun w => adj' u w = true ∧ adj' v w = true)).card = m) := by
  intro adj'
  have hsym' : ∀ u v, adj' u v = adj' v u := by
    intro u v
    by_cases h : u = v
    · simp [adj', h]
    · simp [adj', h, Ne.symm h, hsym]
  have hirr' : ∀ u, adj' u u = false := fun u => by simp [adj']
  have hreg' : ∀ u, (Finset.univ.filter (fun v => adj' u v = true)).card = 2 * m := by
    intro u
    let S1 := (Finset.univ : Finset (Fin (4 * m + 1))).filter (fun v => adj u v = true)
    let S0 := (Finset.univ : Finset (Fin (4 * m + 1))).filter (fun v => adj' u v = true)
    have hdisj : Disjoint S1 S0 := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      by_cases huv : u = v
      · simp [adj', huv] at h2
      · simp [adj', huv, h1] at h2
    have hunion : S1 ∪ S0 = (Finset.univ : Finset (Fin (4 * m + 1))).erase u := by
      ext v
      simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, adj']
      by_cases huv : u = v
      · subst huv; simp [hirr]
      · cases adj u v <;> simp [huv, Ne.symm huv]
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin] at hcard
    have hS1 : S1.card = 2 * m := hreg u
    change S0.card = 2 * m
    omega
  have hcommon : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun w => adj' u w = true ∧ adj' v w = true)).card =
      if adj u v = true then m else m - 1 := by
    intro u v hne
    let rest : Finset (Fin (4 * m + 1)) := (Finset.univ.erase u).erase v
    have hrest : rest.card = 4 * m - 1 := by
      have hv : v ∈ (Finset.univ : Finset (Fin (4 * m + 1))).erase u :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    let N11 := rest.filter (fun w => adj u w = true ∧ adj v w = true)
    let N10 := rest.filter (fun w => adj u w = true ∧ adj v w = false)
    let N01 := rest.filter (fun w => adj u w = false ∧ adj v w = true)
    let N00 := rest.filter (fun w => adj u w = false ∧ adj v w = false)
    have hN00_eq : Finset.univ.filter (fun w => adj' u w = true ∧ adj' v w = true) = N00 := by
      ext w
      simp only [N00, rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, adj']
      by_cases hwu : u = w
      · subst hwu; simp
      · by_cases hwv : v = w
        · subst hwv; simp
        · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
    rw [hN00_eq]
    have hpart : N11.card + N10.card + N01.card + N00.card = rest.card := by
      have hA : (rest.filter (fun w => adj u w = true)).card = N11.card + N10.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w; simp only [N11, N10, Finset.mem_union, Finset.mem_filter]
          cases adj v w <;> simp
        · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.2] at h2; cases h2.2
      have hB : (rest.filter (fun w => adj u w = false)).card = N01.card + N00.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w; simp only [N01, N00, Finset.mem_union, Finset.mem_filter]
          cases adj v w <;> simp
        · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.2] at h2; cases h2.2
      have hC : (rest.filter (fun w => adj u w = true)).card +
          (rest.filter (fun w => adj u w = false)).card = rest.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]
          cases adj u w <;> simp
        · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; cases h2
      omega
    have hdu : N11.card + N10.card = if adj u v = true then 2 * m - 1 else 2 * m := by
      have hA : (rest.filter (fun w => adj u w = true)).card = N11.card + N10.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w; simp only [N11, N10, Finset.mem_union, Finset.mem_filter]
          cases adj v w <;> simp
        · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.2] at h2; cases h2.2
      rw [← hA]
      have hall := hreg u
      cases had : adj u v
      · simp only [Bool.false_eq_true, ite_false]
        have heq : Finset.univ.filter (fun w => adj u w = true) =
            rest.filter (fun w => adj u w = true) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rest, Finset.mem_erase]
          constructor
          · intro hw
            have hwu : w ≠ u := by intro he; subst he; rw [hirr] at hw; cases hw
            have hwv : w ≠ v := by intro he; subst he; rw [had] at hw; cases hw
            exact ⟨⟨hwv, hwu, trivial⟩, hw⟩
          · exact fun h => h.2
        rw [← heq]; exact hall
      · simp only [ite_true]
        have heq : Finset.univ.filter (fun w => adj u w = true) =
            insert v (rest.filter (fun w => adj u w = true)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            rest, Finset.mem_erase]
          constructor
          · intro hw
            by_cases hwv : w = v
            · left; exact hwv
            · right
              have hwu : w ≠ u := by intro he; subst he; rw [hirr] at hw; cases hw
              exact ⟨⟨hwv, hwu, trivial⟩, hw⟩
          · rintro (rfl | ⟨_, hw⟩); exact had; exact hw
        have hnot : v ∉ rest.filter (fun w => adj u w = true) := by simp [rest]
        rw [heq, Finset.card_insert_of_notMem hnot] at hall; omega
    have hdv : N11.card + N01.card = if adj u v = true then 2 * m - 1 else 2 * m := by
      have hA : (rest.filter (fun w => adj v w = true)).card = N11.card + N01.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w; simp only [N11, N01, Finset.mem_union, Finset.mem_filter]
          cases adj u w <;> simp
        · rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1.1] at h2; cases h2.1
      rw [← hA]
      have hall := hreg v
      cases had : adj u v
      · simp only [Bool.false_eq_true, ite_false]
        have had' : adj v u = false := by rw [hsym]; exact had
        have heq : Finset.univ.filter (fun w => adj v w = true) =
            rest.filter (fun w => adj v w = true) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rest, Finset.mem_erase]
          constructor
          · intro hw
            have hwv : w ≠ v := by intro he; subst he; rw [hirr] at hw; cases hw
            have hwu : w ≠ u := by intro he; subst he; rw [had'] at hw; cases hw
            exact ⟨⟨hwv, hwu, trivial⟩, hw⟩
          · exact fun h => h.2
        rw [← heq]; exact hall
      · simp only [ite_true]
        have had' : adj v u = true := by rw [hsym]; exact had
        have heq : Finset.univ.filter (fun w => adj v w = true) =
            insert u (rest.filter (fun w => adj v w = true)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            rest, Finset.mem_erase]
          constructor
          · intro hw
            by_cases hwu : w = u
            · left; exact hwu
            · right
              have hwv : w ≠ v := by intro he; subst he; rw [hirr] at hw; cases hw
              exact ⟨⟨hwv, hwu, trivial⟩, hw⟩
          · rintro (rfl | ⟨_, hw⟩); exact had'; exact hw
        have hnot : u ∉ rest.filter (fun w => adj v w = true) := by simp [rest]
        rw [heq, Finset.card_insert_of_notMem hnot] at hall; omega
    have hN11 : N11.card = if adj u v = true then m - 1 else m := by
      have heq : N11 = Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true) := by
        ext w
        simp only [N11, rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro ⟨h1, h2⟩
          have hwu : w ≠ u := by intro he; subst he; rw [hirr] at h1; cases h1
          have hwv : w ≠ v := by intro he; subst he; rw [hirr] at h2; cases h2
          exact ⟨⟨hwv, hwu, trivial⟩, h1, h2⟩
      rw [heq]
      cases had : adj u v
      · simp [hmu u v hne had]
      · simp [hlam u v hne had]
    cases had : adj u v
    · simp only [had, Bool.false_eq_true, ite_false] at hdu hdv hN11 ⊢; omega
    · simp only [had, ite_true] at hdu hdv hN11 ⊢; omega
  refine ⟨hsym', hirr', hreg', ?_, ?_⟩
  · intro u v hne had'
    have had : adj u v = false := by
      simp only [adj', hne, ite_false] at had'
      cases h : adj u v <;> simp_all
    simpa [had] using hcommon u v hne
  · intro u v hne had'
    have had : adj u v = true := by
      simp only [adj', hne, ite_false] at had'
      cases h : adj u v <;> simp_all
    simpa [had] using hcommon u v hne

/-- **Conference-Graph Exact Rectangle Count (`|D| = 2m + 1`)**:
Reduced to the `|D| = 2m` case via color complementation and `srg_compl` (parameter preservation). -/
theorem rectCount_conferenceMatrix_add_one (m : ℕ) (hm : 1 ≤ m)
    (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m)
    (hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1)
    (hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m)
    (D : Fin (4 * m + 1) → Bool)
    (hD : (Finset.univ.filter (fun u => D u = true)).card = 2 * m + 1) :
    rectCount (fun i j : Fin (4 * m + 1) => if i = j then D i else adj i j) =
      2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 := by
  let adj' : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool := fun u v => if u = v then false else !(adj u v)
  let D' : Fin (4 * m + 1) → Bool := fun u => !(D u)
  rcases srg_compl m hm adj hsym hirr hreg hlam hmu with ⟨hsym', hirr', hreg', hlam', hmu'⟩
  have hD' : (Finset.univ.filter (fun u => D' u = true)).card = 2 * m := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = true))
        (Finset.univ.filter (fun u : Fin (4 * m + 1) => D' u = true)) := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2; simp [D', h1] at h2
    have hunion :
        Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = true) ∪
        Finset.univ.filter (fun u : Fin (4 * m + 1) => D' u = true) = Finset.univ := by
      ext u; simp only [D', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases D u <;> simp
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hD] at hcard
    omega
  have heq : (fun i j : Fin (4 * m + 1) => !(if i = j then D i else adj i j)) =
      (fun i j : Fin (4 * m + 1) => if i = j then D' i else adj' i j) := by
    funext i j
    by_cases h : i = j <;> simp [D', adj', h]
  rw [← rectCount_not, heq]
  exact rectCount_conferenceMatrix m hm adj' hsym' hirr' hreg' hlam' hmu' D' hD'

/-- **Unified Conference-Graph Exact Rectangle Count (`|D| = 2m` or `|D| = 2m + 1`)**. -/
theorem rectCount_conferenceMatrix_any (m : ℕ) (hm : 1 ≤ m)
    (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m)
    (hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1)
    (hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m)
    (D : Fin (4 * m + 1) → Bool)
    (hD : (Finset.univ.filter (fun u => D u = true)).card = 2 * m ∨
          (Finset.univ.filter (fun u => D u = true)).card = 2 * m + 1) :
    rectCount (fun i j : Fin (4 * m + 1) => if i = j then D i else adj i j) =
      2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 := by
  rcases hD with h2m | h2m1
  · exact rectCount_conferenceMatrix m hm adj hsym hirr hreg hlam hmu D h2m
  · exact rectCount_conferenceMatrix_add_one m hm adj hsym hirr hreg hlam hmu D h2m1

/-- **Main Conference-Graph Theorem (`|D| ∈ {2m, 2m + 1}`)**:
Any `srg(4m + 1, 2m, m - 1, m)` with any `2m` or `2m + 1` diagonal entries set to `true`
achieves the parity lower bound `ρ(4m + 1, 4m + 1) = 2m²(m - 1)(4m + 1) + 2m²`. -/
theorem rho_4m_add_1_eq_of_srg_any (m : ℕ) (hm : 1 ≤ m)
    (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m)
    (hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1)
    (hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m)
    (D : Fin (4 * m + 1) → Bool)
    (hD : (Finset.univ.filter (fun u => D u = true)).card = 2 * m ∨
          (Finset.univ.filter (fun u => D u = true)).card = 2 * m + 1) :
    rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 :=
  le_antisymm
    (le_trans (rho_le _) (le_of_eq (rectCount_conferenceMatrix_any m hm adj hsym hirr hreg hlam hmu D hD)))
    (rho_4m_add_1_ge m)

/-! ### Part 3: Full Infinite Paley Prime-Power Theorems via `GaloisField p k` -/

section FiniteFieldPaley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- In any finite field of odd cardinality, `(2 : F) ≠ 0`. -/
private lemma two_ne_zero_of_odd_card {k : ℕ} (hcard : Fintype.card F = 2 * k + 1) :
    (2 : F) ≠ 0 := by
  intro h2
  have h2smul : 2 • (1 : F) = 0 := by simpa using h2
  have hdvd2 : addOrderOf (1 : F) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2smul
  have hne1 : addOrderOf (1 : F) ≠ 1 := by
    intro h1; have h0 := addOrderOf_nsmul_eq_zero (1 : F); rw [h1, one_nsmul] at h0; exact one_ne_zero h0
  have hpos : 0 < addOrderOf (1 : F) := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite 1)
  have hle : addOrderOf (1 : F) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  have hord : addOrderOf (1 : F) = 2 := by omega
  have hdvd : 2 ∣ Fintype.card F := by rw [← hord]; exact addOrderOf_dvd_card
  omega

/-- Number of nonzero squares in a finite field of odd order `2k + 1` is `k`. -/
private lemma card_nonzero_squares {k : ℕ} (hcard : Fintype.card F = 2 * k + 1) :
    (Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u)).card = k := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hcard
  let Sq := Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u)
  let Nz := (Finset.univ : Finset F).erase 0
  have hNz : Nz.card = 2 * k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; omega
  -- Fiber of x ↦ x * x over each u ∈ Sq has cardinality 2
  have hfib : ∀ u ∈ Sq, (Nz.filter (fun x => x * x = u)).card = 2 := by
    intro u hu
    simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu.2 with ⟨r, rfl⟩
    have hr : r ≠ 0 := fun h => hu.1 (by simp [h])
    have hne : r ≠ -r := by
      intro heq
      have : (2 : F) * r = 0 := by
        calc (2 : F) * r = r + r := two_mul r
          _ = r + -r := by rw [← heq]
          _ = 0 := add_neg_cancel r
      rcases mul_eq_zero.mp this with h | h; exact h2 h; exact hr h
    have hset : Nz.filter (fun x => x * x = r * r) = {r, -r} := by
      ext x
      simp only [Nz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨_, hsq⟩
        have hfac : (x - r) * (x + r) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact sub_eq_zero.mp h
        · right; exact eq_neg_of_add_eq_zero_left h
      · rintro (rfl | rfl)
        · exact ⟨hr, rfl⟩
        · exact ⟨neg_ne_zero.mpr hr, by ring⟩
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x : F => x * x) (s := Nz) (t := Sq)
    (fun x hx => by
      rw [Finset.mem_coe] at hx ⊢
      simp only [Nz, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mul_ne_zero hx hx, ⟨x, rfl⟩⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hNz] at hsum
  change Sq.card = k; omega

/-- `-1` is a square in `F` iff `4 ∣ Fintype.card F - 1`. -/
private lemma isSquare_neg_one_of_four_dvd {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card F = 4 * m + 1) : IsSquare (-1 : F) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card (k := 2 * m) (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 4 * m := by
    have hmem : ∀ x : Fˣ, x ∈ Subgroup.zpowers g := hg
    rw [orderOf_eq_card_of_forall_mem_zpowers hmem, Nat.card_eq_fintype_card, Fintype.card_units, hcard]; omega
  let a : Fˣ := g ^ (2 * m)
  have ha2 : a ^ 2 = 1 := by
    dsimp only [a]; rw [← pow_mul, show 2 * m * 2 = 4 * m by ring, ← hord, pow_orderOf_eq_one]
  have ha_ne1 : a ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ 2 * m := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by omega) hdvd
    omega
  have ha_val : (a : F) = -1 := by
    have hsq : ((a : F) - 1) * ((a : F) + 1) = 0 := by
      have : (a : F) ^ 2 = 1 := by have h' := congrArg (Units.val : Fˣ → F) ha2; simpa using h'
      linear_combination this
    rcases mul_eq_zero.mp hsq with h | h
    · exfalso; apply ha_ne1; ext; exact sub_eq_zero.mp h
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  rw [← ha_val]; dsimp only [a]
  have : g ^ (2 * m) = g ^ m * g ^ m := by rw [← pow_add, two_mul]
  rw [this]; rfl

private lemma not_isSquare_neg_one_of_4m_sub_1 {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card F = 4 * m - 1) : ¬ IsSquare (-1 : F) := by
  rintro ⟨r, hr⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card (k := 2 * m - 1) (by omega)
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact neg_ne_zero.mpr one_ne_zero hr
  let u : Fˣ := Units.mk0 r hr_ne
  have hu2 : (u : F) ^ 2 = -1 := by simp [u, sq, hr.symm]
  have hu4 : u ^ 4 = 1 := by
    ext; push_cast
    calc (u : F) ^ 4 = ((u : F) ^ 2) ^ 2 := by ring
      _ = (-1 : F) ^ 2 := by rw [hu2]
      _ = 1 := by ring
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro h1
    have hv : (u : F) ^ 2 = 1 := by have h' := congrArg (Units.val : Fˣ → F) h1; simpa using h'
    rw [hu2] at hv
    have : (2 : F) = 0 := by linear_combination -hv
    exact h2 this
  have hord : orderOf u = 4 := by
    have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hpos : 0 < orderOf u := orderOf_pos u
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf u ≠ 1 := by
      intro h; have := orderOf_eq_one_iff.mp h; apply hu2_ne; simp [this]
    have hne2 : orderOf u ≠ 2 := by
      intro h; apply hu2_ne; rw [← h]; exact pow_orderOf_eq_one u
    have hne3 : orderOf u ≠ 3 := by intro h; rw [h] at hdvd; omega
    omega
  have hcard_dvd : 4 ∣ Fintype.card Fˣ := by
    rw [← hord]; exact orderOf_dvd_card
  rw [Fintype.card_units, hcard] at hcard_dvd
  omega

/-- **Universal Finite-Field `x² - y² = 1` Counting Lemma**:
For EVERY finite field `F` of odd order `q = 4m - 1` OR `q = 4m + 1` (`m ≥ 1`),
the number of pairs `(u, v)` of nonzero squares in `F` with `u - v = 1` is EXACTLY `m - 1`! -/
private lemma card_square_pairs_diff_one {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card F = 4 * m - 1 ∨ Fintype.card F = 4 * m + 1) :
    (Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u ∧ (u - 1) ≠ 0 ∧ IsSquare (u - 1))).card =
    m - 1 := by
  have h2 : (2 : F) ≠ 0 := by
    rcases hcard with h | h
    · exact two_ne_zero_of_odd_card (k := 2 * m - 1) (by omega)
    · exact two_ne_zero_of_odd_card (k := 2 * m) (by omega)
  -- Step 1: Total solutions (x, y) to x² - y² = 1 is card F - 1 (bijection with w ∈ F \ {0})
  let SolAll := (Finset.univ : Finset (F × F)).filter (fun p => p.1 * p.1 - p.2 * p.2 = 1)
  have hSolAll : SolAll.card = Fintype.card F - 1 := by
    have hNz : ((Finset.univ : Finset F).erase 0).card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [← hNz]
    refine Finset.card_bij (fun p _ => p.1 + p.2) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [SolAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h0
      have hfac : (x + y) * (x - y) = 1 := by linear_combination hp
      rw [h0, zero_mul] at hfac; exact zero_ne_one hfac
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      simp only [SolAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hf1 : (x₁ + y₁) * (x₁ - y₁) = 1 := by linear_combination hp₁
      have hf2 : (x₂ + y₂) * (x₂ - y₂) = 1 := by linear_combination hp₂
      have hne : x₁ + y₁ ≠ 0 := fun h => by rw [h, zero_mul] at hf1; exact zero_ne_one hf1
      have hsub : x₁ - y₁ = x₂ - y₂ := by
        apply mul_left_cancel₀ hne
        rw [hf1, heq, hf2]
      have hx : x₁ = x₂ := by
        have : (2 : F) * (x₁ - x₂) = 0 := by linear_combination heq + hsub
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
      have hy : y₁ = y₂ := by linear_combination heq - hx
      exact Prod.ext hx hy
    · intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      refine ⟨((w + w⁻¹) / 2, (w - w⁻¹) / 2), ?_, ?_⟩
      · simp only [SolAll, Finset.mem_filter, Finset.mem_univ, true_and]
        field_simp [h2, hw]; ring
      · field_simp [h2]; ring
  -- Step 2: Exclude solutions with y = 0 (always 2: (1,0), (-1,0)) and x = 0 (0 if 4m-1, 2 if 4m+1)
  let SolNz := SolAll.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)
  let SolY0 := SolAll.filter (fun p => p.2 = 0)
  let SolX0 := SolAll.filter (fun p => p.1 = 0)
  have hY0 : SolY0.card = 2 := by
    have hne : ((1 : F), (0 : F)) ≠ (-1, 0) := by
      intro h; have h1 : (1 : F) = -1 := congrArg Prod.fst h
      apply h2; linear_combination h1
    have hset : SolY0 = {(1, 0), (-1, 0)} := by
      ext ⟨x, y⟩
      simp only [SolY0, SolAll, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, rfl⟩
        have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hxy
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact ⟨sub_eq_zero.mp h, rfl⟩
        · right; exact ⟨eq_neg_of_add_eq_zero_left h, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
    rw [hset, Finset.card_pair hne]
  have hSolNz_card : SolNz.card = 4 * (m - 1) := by
    have hpart : SolAll.card = SolNz.card + SolY0.card + SolX0.card := by
      have hdis1 : Disjoint SolY0 SolX0 := by
        rw [Finset.disjoint_filter]
        intro ⟨x, y⟩ hp hy hx
        simp only [SolAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp only at hx hy; rw [hx, hy] at hp; simp at hp
      have hdis2 : Disjoint SolNz (SolY0 ∪ SolX0) := by
        rw [Finset.disjoint_left]
        intro p hp h2'
        simp only [SolNz, SolY0, SolX0, Finset.mem_filter, Finset.mem_union] at hp h2'
        rcases h2' with h | h; exact hp.2.2 h.2; exact hp.2.1 h.2
      have hunion : SolNz ∪ (SolY0 ∪ SolX0) = SolAll := by
        ext p; simp only [SolNz, SolY0, SolX0, Finset.mem_union, Finset.mem_filter]
        by_cases h1 : p.1 = 0 <;> by_cases h2' : p.2 = 0 <;> tauto
      rw [← hunion, Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1]
      omega
    rcases hcard with hc | hc
    · have hX0 : SolX0.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨x, y⟩ hp hx
        simp only [SolAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp only at hx; rw [hx] at hp
        apply not_isSquare_neg_one_of_4m_sub_1 hm hc
        exact ⟨y, by linear_combination hp⟩
      omega
    · have hX0 : SolX0.card = 2 := by
        obtain ⟨i, hi⟩ := isSquare_neg_one_of_four_dvd hm hc
        have hi_ne : i ≠ -i := by
          intro h; apply h2
          have : (2 : F) * i = 0 := by linear_combination h
          have hi0 : i ≠ 0 := fun h0 => by rw [h0, mul_zero] at hi; exact neg_ne_zero.mpr one_ne_zero hi
          exact (mul_eq_zero.mp this).resolve_right hi0
        have hne : ((0 : F), i) ≠ (0, -i) := fun h => hi_ne (congrArg Prod.snd h)
        have hset : SolX0 = {(0, i), (0, -i)} := by
          ext ⟨x, y⟩
          simp only [SolX0, SolAll, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hxy, rfl⟩
            have hfac : (y - i) * (y + i) = 0 := by linear_combination -hxy + hi
            rcases mul_eq_zero.mp hfac with h | h
            · left; exact ⟨rfl, sub_eq_zero.mp h⟩
            · right; exact ⟨rfl, eq_neg_of_add_eq_zero_left h⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨by linear_combination hi, rfl⟩
            · exact ⟨by linear_combination hi, rfl⟩
        rw [hset, Finset.card_pair hne]
      omega
  -- Step 3: Map (x, y) ↦ x * x is 4-to-1 onto T = {u | u ≠ 0 ∧ IsSquare u ∧ u - 1 ≠ 0 ∧ IsSquare (u - 1)}
  let T := Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u ∧ (u - 1) ≠ 0 ∧ IsSquare (u - 1))
  have hfib : ∀ u ∈ T, (SolNz.filter (fun p => p.1 * p.1 = u)).card = 4 := by
    intro u hu
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hu0, ⟨rx, hrx⟩, hu1, ⟨ry, hry⟩⟩
    have hrx0 : rx ≠ 0 := fun h => hu0 (by rw [hrx, h, mul_zero])
    have hry0 : ry ≠ 0 := fun h => hu1 (by rw [hry, h, mul_zero])
    have hnx : rx ≠ -rx := fun h => h2 ((mul_eq_zero.mp (by linear_combination h : (2 : F) * rx = 0)).resolve_right hrx0)
    have hny : ry ≠ -ry := fun h => h2 ((mul_eq_zero.mp (by linear_combination h : (2 : F) * ry = 0)).resolve_right hry0)
    have hset : SolNz.filter (fun p => p.1 * p.1 = u) =
        ({rx, -rx} : Finset F) ×ˢ ({ry, -ry} : Finset F) := by
      ext ⟨x, y⟩
      rw [Finset.mem_product]
      simp only [SolNz, SolAll, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxy, _, _⟩, hxsq⟩
        have hfx : (x - rx) * (x + rx) = 0 := by linear_combination hxsq + hrx
        have hfy : (y - ry) * (y + ry) = 0 := by linear_combination -hxy + hxsq + hry
        constructor
        · rcases mul_eq_zero.mp hfx with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact eq_neg_of_add_eq_zero_left h
        · rcases mul_eq_zero.mp hfy with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact eq_neg_of_add_eq_zero_left h
      · rintro ⟨(rfl | rfl), (rfl | rfl)⟩ <;>
        exact ⟨⟨by linear_combination -hrx + hry, by simp [hrx0], by simp [hry0]⟩, by linear_combination -hrx⟩
    rw [hset, Finset.card_product, Finset.card_pair hnx, Finset.card_pair hny]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : F × F => p.1 * p.1) (s := SolNz) (t := T)
    (fun ⟨x, y⟩ hp => by
      rw [Finset.mem_coe] at hp ⊢
      simp only [SolNz, SolAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mul_ne_zero hp.2.1 hp.2.1, ⟨x, rfl⟩, ?_, ?_⟩
      · have : x * x - 1 = y * y := by linear_combination hp.1
        rw [this]; exact mul_ne_zero hp.2.2 hp.2.2
      · exact ⟨y, by linear_combination hp.1⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hSolNz_card] at hsum
  change T.card = m - 1; omega

/-- **Infinite Family I Theorem**: For EVERY finite field `F` of cardinality `4m - 1` (`m ≥ 1`),
`ρ(4m - 1, 4m - 1) = C(4m - 1, 2) * (m - 1)²`! -/
theorem rho_eq_of_finite_field_4m_sub_1 (m : ℕ) (hm : 1 ≤ m)
    (hcard : Fintype.card F = 4 * m - 1) :
    rho (4 * m - 1) (4 * m - 1) = (4 * m - 1).choose 2 * (m - 1) ^ 2 := by
  let e : Fin (4 * m - 1) ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  let f : Coloring2D (4 * m - 1) (4 * m - 1) :=
    fun i j => decide (e j - e i ≠ 0 ∧ IsSquare (e j - e i))
  refine rho_4m_sub_1_eq_of_design m hm f (fun j₁ j₂ hlt => ?_)
  have hne : e j₁ ≠ e j₂ := fun h => ne_of_lt hlt (e.injective h)
  have hSq : (Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u)).card = 2 * m - 1 :=
    card_nonzero_squares (k := 2 * m - 1) (by omega)
  have hneg : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_4m_sub_1 hm hcard
  -- Helper: either (y₂ - y₁) is a nonzero square or (y₁ - y₂) is!
  have htrich : ∀ d : F, d ≠ 0 → IsSquare d ∨ IsSquare (-d) := by
    intro d hd
    by_cases hs : IsSquare d
    · left; exact hs
    · right
      -- Multiplying by d maps Sq into NonSq, wait: simpler via card of Sq = (card - 1)/2:
      -- In Fˣ (cyclic!), every non-square is a square times any fixed non-square (-1)!
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hu : ∃ n : ℤ, g ^ n = Units.mk0 d hd := hg (Units.mk0 d hd)
      rcases hu with ⟨n, hn⟩
      -- Also -1 = g ^ k with k odd (since -1 is not a square!)
      have hneg_u : ∃ k : ℤ, g ^ k = (-1 : Fˣ) := hg (-1)
      rcases hneg_u with ⟨k, hk⟩
      have hkeven : ¬ (2 ∣ k) := by
        rintro ⟨t, rfl⟩
        apply hneg; refine ⟨((g ^ t : Fˣ) : F), ?_⟩
        have : g ^ (2 * t) = g ^ t * g ^ t := by rw [two_mul, zpow_add]
        have hval : ((g ^ (2 * t) : Fˣ) : F) = -1 := by rw [hk]; rfl
        rw [← hval, this]; rfl
      have hneven : ¬ (2 ∣ n) := by
        rintro ⟨t, rfl⟩
        apply hs; refine ⟨((g ^ t : Fˣ) : F), ?_⟩
        have : g ^ (2 * t) = g ^ t * g ^ t := by rw [two_mul, zpow_add]
        have hval : ((g ^ (2 * t) : Fˣ) : F) = d := by rw [hn]; rfl
        rw [← hval, this]; rfl
      -- Both n and k are odd, so k + n is even → (-1) * d = -d is a square!
      have hsum_even : 2 ∣ (k + n) := by omega
      rcases hsum_even with ⟨t, ht⟩
      refine ⟨((g ^ t : Fˣ) : F), ?_⟩
      have hmul : g ^ (k + n) = (-1 : Fˣ) * Units.mk0 d hd := by rw [zpow_add, hk, hn]
      have hval : ((g ^ (k + n) : Fˣ) : F) = -d := by rw [hmul]; simp
      rw [← hval, ht, two_mul, zpow_add]; rfl
  -- Compute k_R for any pair (a, b) with a ≠ b:
  have hkR_aux : ∀ a b : F, a ≠ b → IsSquare (b - a) →
      (Finset.univ.filter (fun x : F =>
        (a - x ≠ 0 ∧ IsSquare (a - x)) ∧ (b - x ≠ 0 ∧ IsSquare (b - x)))).card = m - 1 := by
    intro a b hab hba
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    rw [← card_square_pairs_diff_one (F := F) hm (Or.inl hcard)]
    refine Finset.card_bij (fun x _ => (b - x) / (b - a)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hsub1 : (b - x) / (b - a) - 1 = (a - x) / (b - a) := by field_simp [hd]; ring
      rw [hsub1]
      rcases hba with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h => hd (by rw [hr, h, mul_zero])
      rcases hx.1.2 with ⟨sa, hsa⟩
      rcases hx.2.2 with ⟨sb, hsb⟩
      refine ⟨div_ne_zero hx.2.1 hd, ⟨sb / r, by rw [hsb, hr]; field_simp [hr0]⟩,
              div_ne_zero hx.1.1 hd, ⟨sa / r, by rw [hsa, hr]; field_simp [hr0]⟩⟩
    · intro x₁ _ x₂ _ heq
      have h1 : b - x₁ = b - x₂ := (div_left_inj' hd).mp heq
      linear_combination -h1
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨b - u * (b - a), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : b - (b - u * (b - a)) = u * (b - a) := by ring
        have h2 : a - (b - u * (b - a)) = (u - 1) * (b - a) := by ring
        rw [h1, h2]
        exact ⟨⟨mul_ne_zero hu.2.2.1 hd, hu.2.2.2.mul hba⟩,
               ⟨mul_ne_zero hu.1 hd, hu.2.1.mul hba⟩⟩
      · field_simp [hd]; ring
  have hkR : kCol f true j₁ j₂ = m - 1 := by
    have hbij : kCol f true j₁ j₂ =
        (Finset.univ.filter (fun x : F =>
          (e j₁ - x ≠ 0 ∧ IsSquare (e j₁ - x)) ∧ (e j₂ - x ≠ 0 ∧ IsSquare (e j₂ - x)))).card := by
      unfold kCol
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, e.apply_symm_apply]
        exact hx
    rw [hbij]
    rcases htrich (e j₂ - e j₁) (sub_ne_zero.mpr hne.symm) with hs | hs
    · exact hkR_aux (e j₁) (e j₂) hne hs
    · have hswap : (Finset.univ.filter (fun x : F =>
          (e j₁ - x ≠ 0 ∧ IsSquare (e j₁ - x)) ∧ (e j₂ - x ≠ 0 ∧ IsSquare (e j₂ - x)))) =
        Finset.univ.filter (fun x : F =>
          (e j₂ - x ≠ 0 ∧ IsSquare (e j₂ - x)) ∧ (e j₁ - x ≠ 0 ∧ IsSquare (e j₁ - x))) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hswap]
      exact hkR_aux (e j₂) (e j₁) hne.symm (by simpa using hs)
  -- Every column has weight 2m - 1, so k_R - k_B = (2m-1) + (2m-1) - (4m-1) = -1 => k_B = m!
  have hcol : ∀ j : Fin (4 * m - 1), colWt f j = 2 * m - 1 := by
    intro j
    rw [← hSq]
    unfold colWt
    refine Finset.card_bij (fun i _ => e j - e i) ?_ ?_ ?_
    · intro i hi; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; apply e.injective; linear_combination -h
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨e.symm (e j - u), ?_, by simp⟩
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, e.apply_symm_apply]
      simpa [Nat.choose] using hu
  have hdiff := kCol_sub_eq_colWt f j₁ j₂
  rw [hcol j₁, hcol j₂, hkR] at hdiff
  have hkB : kCol f false j₁ j₂ = m := by omega
  exact ⟨hkR, hkB⟩

/-- **Infinite Family II Theorem**: For EVERY finite field `F` of cardinality `4m + 1` (`m ≥ 1`),
`ρ(4m + 1, 4m + 1) = 2m²(m - 1)(4m + 1) + 2m²`! -/
theorem rho_eq_of_finite_field_4m_add_1 (m : ℕ) (hm : 1 ≤ m)
    (hcard : Fintype.card F = 4 * m + 1) :
    rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 := by
  let e : Fin (4 * m + 1) ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  let adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool :=
    fun u v => decide (e u ≠ e v ∧ IsSquare (e v - e u))
  let D : Fin (4 * m + 1) → Bool := fun u => decide (u.1 < 2 * m)
  have hneg : IsSquare (-1 : F) := isSquare_neg_one_of_four_dvd hm hcard
  have hSq : (Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u)).card = 2 * m :=
    card_nonzero_squares (k := 2 * m) (by omega)
  have hsym : ∀ u v, adj u v = adj v u := by
    intro u v
    simp only [adj, decide_eq_decide]
    constructor
    · rintro ⟨hne, hs⟩
      refine ⟨hne.symm, ?_⟩
      have : e u - e v = (-1 : F) * (e v - e u) := by ring
      rw [this]; exact hneg.mul hs
    · rintro ⟨hne, hs⟩
      refine ⟨hne.symm, ?_⟩
      have : e v - e u = (-1 : F) * (e u - e v) := by ring
      rw [this]; exact hneg.mul hs
  have hirr : ∀ u, adj u u = false := by intro u; simp [adj]
  have hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m := by
    intro u
    rw [← hSq]
    refine Finset.card_bij (fun v _ => e v - e u) ?_ ?_ ?_
    · intro v hv
      simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hv ⊢
      exact ⟨sub_ne_zero.mpr hv.1.symm, hv.2⟩
    · intro v₁ _ v₂ _ h; apply e.injective; linear_combination h
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨e.symm (e u + d), ?_, by simp⟩
      simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, e.apply_symm_apply]
      exact ⟨by intro h; apply hd.1; linear_combination -h, by simpa using hd.2⟩
  have hlam : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1 := by
    intro u v huv had
    simp only [adj, decide_eq_true_eq] at had
    have hd : e v - e u ≠ 0 := sub_ne_zero.mpr had.1.symm
    rw [← card_square_pairs_diff_one (F := F) hm (Or.inr hcard)]
    refine Finset.card_bij (fun w _ => (e w - e u) / (e v - e u)) ?_ ?_ ?_
    · intro w hw
      simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw ⊢
      have hsub1 : (e w - e u) / (e v - e u) - 1 = (e w - e v) / (e v - e u) := by
        field_simp [hd]; ring
      rw [hsub1]
      rcases had.2 with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h => hd (by rw [hr, h, mul_zero])
      rcases hw.1.2 with ⟨su, hsu⟩
      rcases hw.2.2 with ⟨sv, hsv⟩
      refine ⟨div_ne_zero (sub_ne_zero.mpr hw.1.1.symm) hd,
              ⟨su / r, by rw [hsu, hr]; field_simp [hr0]⟩,
              div_ne_zero (sub_ne_zero.mpr hw.2.1.symm) hd,
              ⟨sv / r, by rw [hsv, hr]; field_simp [hr0]⟩⟩
    · intro w₁ _ w₂ _ heq
      apply e.injective
      have := (div_left_inj' hd).mp heq; linear_combination this
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨e.symm (e u + t * (e v - e u)), ?_, ?_⟩
      · simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, e.apply_symm_apply]
        have h1 : e u + t * (e v - e u) - e u = t * (e v - e u) := by ring
        have h2 : e u + t * (e v - e u) - e v = (t - 1) * (e v - e u) := by ring
        refine ⟨⟨fun h => mul_ne_zero ht.1 hd (by linear_combination -h), by rw [h1]; exact ht.2.1.mul had.2⟩,
                ⟨fun h => mul_ne_zero ht.2.2.1 hd (by linear_combination -h), by rw [h2]; exact ht.2.2.2.mul had.2⟩⟩
      · simp only [e.apply_symm_apply]; field_simp [hd]; ring
  have hmu : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m := by
    intro u v huv had
    have hne : e u ≠ e v := fun h => huv (e.injective h)
    have hnsq : ¬ IsSquare (e v - e u) := by
      simp only [adj, decide_eq_false_iff_not] at had; tauto
    have hd : e v - e u ≠ 0 := sub_ne_zero.mpr hne.symm
    -- Bijection w ↦ (e w - e u) / (e w - e v) from N(u) ∩ N(v) to {t ∈ Sq \ {1} | ¬ IsSquare (t - 1)}.
    let Sq1 := Finset.univ.filter (fun t : F => t ≠ 0 ∧ IsSquare t ∧ t ≠ 1)
    let SqBoth := Finset.univ.filter (fun t : F => t ≠ 0 ∧ IsSquare t ∧ t - 1 ≠ 0 ∧ IsSquare (t - 1))
    let SqDiff := Finset.univ.filter (fun t : F => t ≠ 0 ∧ IsSquare t ∧ t - 1 ≠ 0 ∧ ¬ IsSquare (t - 1))
    have hSq1 : Sq1.card = 2 * m - 1 := by
      have h1mem : (1 : F) ∈ Finset.univ.filter (fun t : F => t ≠ 0 ∧ IsSquare t) := by
        simp [IsSquare.one]
      have heq : Sq1 = (Finset.univ.filter (fun t : F => t ≠ 0 ∧ IsSquare t)).erase 1 := by
        ext t; simp only [Sq1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [heq, Finset.card_erase_of_mem h1mem, hSq]
    have hSqDiff : SqDiff.card = m := by
      have hsp : SqBoth.card + SqDiff.card = Sq1.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext t
          simp only [SqBoth, SqDiff, Sq1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsub : t - 1 ≠ 0 ↔ t ≠ 1 := sub_ne_zero
          rw [hsub]; by_cases hs : IsSquare (t - 1) <;> tauto
        · rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h2.2.2.2 h1.2.2.2
      have hB : SqBoth.card = m - 1 := card_square_pairs_diff_one hm (Or.inr hcard)
      omega
    refine Eq.trans ?_ hSqDiff
    refine Finset.card_bij (fun w _ => (e w - e u) / (e w - e v)) ?_ ?_ ?_
    · intro w hw
      simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw
      simp only [SqDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hwu : e w - e u ≠ 0 := sub_ne_zero.mpr hw.1.1.symm
      have hwv : e w - e v ≠ 0 := sub_ne_zero.mpr hw.2.1.symm
      have hsub : (e w - e u) / (e w - e v) - 1 = (e v - e u) / (e w - e v) := by field_simp [hwv]; ring
      refine ⟨div_ne_zero hwu hwv, ?_, by rw [hsub]; exact div_ne_zero hd hwv, ?_⟩
      · rcases hw.1.2 with ⟨su, hsu⟩; rcases hw.2.2 with ⟨sv, hsv⟩
        have hsv0 : sv ≠ 0 := fun h => hwv (by rw [hsv, h, mul_zero])
        exact ⟨su / sv, by rw [hsu, hsv]; field_simp [hsv0]⟩
      · rw [hsub]; intro hsq; apply hnsq
        have hrew : e v - e u = ((e v - e u) / (e w - e v)) * (e w - e v) := by field_simp [hwv]
        rw [hrew]; exact hsq.mul hw.2.2

    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw₁ hw₂
      have hw1 : e w₁ - e v ≠ 0 := sub_ne_zero.mpr hw₁.2.1.symm
      have hw2 : e w₂ - e v ≠ 0 := sub_ne_zero.mpr hw₂.2.1.symm
      have h1 : (e w₁ - e u) * (e w₂ - e v) = (e w₂ - e u) * (e w₁ - e v) := by
        rwa [div_eq_div_iff hw1 hw2] at heq
      have h2 : (e w₁ - e w₂) * (e v - e u) = 0 := by linear_combination -h1
      apply e.injective
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hd)
    · intro t ht
      simp only [SqDiff, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have ht1 : t - 1 ≠ 0 := ht.2.2.1
      -- Solve (x - e u) / (x - e v) = t => x = (t * e v - e u) / (t - 1)
      let x := (t * e v - e u) / (t - 1)
      have hxu : x - e u = t * ((e v - e u) / (t - 1)) := by dsimp [x]; field_simp [ht1]; ring
      have hxv : x - e v = (e v - e u) / (t - 1) := by dsimp [x]; field_simp [ht1]; ring
      -- Both e v - e u and t - 1 are non-squares, so their quotient IS a square!
      have hq_sq : IsSquare ((e v - e u) / (t - 1)) := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
        obtain ⟨a, ha⟩ := hg (Units.mk0 (e v - e u) hd)
        obtain ⟨b, hb⟩ := hg (Units.mk0 (t - 1) ht1)
        dsimp only at ha hb
        have ha_odd : ¬ (2 ∣ a) := by
          rintro ⟨r, rfl⟩; apply hnsq; refine ⟨((g ^ r : Fˣ) : F), ?_⟩
          have hval : ((g ^ (2 * r) : Fˣ) : F) = e v - e u := by rw [ha]; rfl
          rw [← hval, two_mul, zpow_add]; rfl
        have hb_odd : ¬ (2 ∣ b) := by
          rintro ⟨r, rfl⟩; apply ht.2.2.2; refine ⟨((g ^ r : Fˣ) : F), ?_⟩
          have hval : ((g ^ (2 * r) : Fˣ) : F) = t - 1 := by rw [hb]; rfl
          rw [← hval, two_mul, zpow_add]; rfl
        have hdiff_even : 2 ∣ (a - b) := by omega
        rcases hdiff_even with ⟨r, hr⟩
        refine ⟨((g ^ r : Fˣ) : F), ?_⟩
        have hval : ((g ^ (a - b) : Fˣ) : F) = (e v - e u) / (t - 1) := by
          rw [zpow_sub, ha, hb]; simp [div_eq_mul_inv]
        rw [← hval, hr, two_mul, zpow_add]; rfl
      refine ⟨e.symm x, ?_, ?_⟩
      · simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, e.apply_symm_apply]
        refine ⟨⟨fun h => mul_ne_zero ht.1 (div_ne_zero hd ht1) (by rw [← hxu, ← h, sub_self]),
                 by rw [hxu]; exact ht.2.1.mul hq_sq⟩,
                ⟨fun h => div_ne_zero hd ht1 (by rw [← hxv, ← h, sub_self]),
                 by rw [hxv]; exact hq_sq⟩⟩
      · simp only [e.apply_symm_apply, hxu, hxv]
        have hq0 : (e v - e u) / (t - 1) ≠ 0 := div_ne_zero hd ht1
        field_simp [hq0]
  have hD : (Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = true)).card = 2 * m := by
    have hbij : (Finset.univ.filter (fun u : Fin (4 * m + 1) => D u = true)).card =
        (Finset.univ : Finset (Fin (2 * m))).card := by
      refine Finset.card_bij (fun u hu => ⟨u.1, by simp [D] at hu; exact hu⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h)
      · intro v _
        refine ⟨⟨v.1, by omega⟩, ?_, by ext; rfl⟩
        simp [D, v.2]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact rho_4m_add_1_eq_of_srg m hm adj hsym hirr hreg hlam hmu D hD

end FiniteFieldPaley

/-! ### Prime-Power Corollaries via `GaloisField p k` -/

/-- For EVERY prime power `q = p^k = 4m - 1`, `ρ(q, q) = C(q, 2) * (m - 1)²`. -/
theorem rho_prime_pow_4m_sub_1 (p k m : ℕ) [Fact (Nat.Prime p)] (hk : k ≠ 0) (hm : 1 ≤ m)
    (hq : p ^ k = 4 * m - 1) :
    rho (4 * m - 1) (4 * m - 1) = (4 * m - 1).choose 2 * (m - 1) ^ 2 := by
  classical
  have : NeZero k := ⟨hk⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  exact rho_eq_of_finite_field_4m_sub_1 (F := GaloisField p k) m hm
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk, hq])

/-- For EVERY prime power `q = p^k = 4m + 1`, `ρ(q, q) = 2m²(m - 1)(4m + 1) + 2m²`. -/
theorem rho_prime_pow_4m_add_1 (p k m : ℕ) [Fact (Nat.Prime p)] (hk : k ≠ 0) (hm : 1 ≤ m)
    (hq : p ^ k = 4 * m + 1) :
    rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 := by
  classical
  have : NeZero k := ⟨hk⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  exact rho_eq_of_finite_field_4m_add_1 (F := GaloisField p k) m hm
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk, hq])

/-! ### Flagship Exact Diagonal Values (OEIS A399620) -/

theorem rho_5_5_eq : rho 5 5 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using rho_prime_pow_4m_add_1 5 1 1 (by decide) (by decide) (by decide)

theorem rho_7_7_eq : rho 7 7 = 21 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa [Nat.choose] using rho_prime_pow_4m_sub_1 7 1 2 (by decide) (by decide) (by decide)

theorem rho_9_9_eq : rho 9 9 = 80 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using rho_prime_pow_4m_add_1 3 2 2 (by decide) (by decide) (by decide)

theorem rho_11_11_eq : rho 11 11 = 220 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  simpa [Nat.choose] using rho_prime_pow_4m_sub_1 11 1 3 (by decide) (by decide) (by decide)

theorem rho_13_13_eq : rho 13 13 = 486 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  simpa using rho_prime_pow_4m_add_1 13 1 3 (by decide) (by decide) (by decide)

/-- Sylvester Hadamard `(15, 7, 3)` design gives `ρ(15, 15) = 945`. -/
def sylvester15 : Coloring2D 15 15 := fun i j =>
  let a := i.1 + 1
  let b := j.1 + 1
  let x := a &&& b
  ((x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)) % 2 == 0

theorem rho_15_15_eq : rho 15 15 = 945 := by
  have h := rho_4m_sub_1_eq_of_design 4 (by decide) sylvester15 (by decide)
  simpa [Nat.choose] using h

theorem rho_17_17_eq : rho 17 17 = 1664 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  simpa using rho_prime_pow_4m_add_1 17 1 4 (by decide) (by decide) (by decide)

/-- **Improves Alm & Miller Table 4 (`2820 → 2736` EXACT!)**: `ρ(19, 19) = 2736`. -/
theorem rho_19_19_eq : rho 19 19 = 2736 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  simpa [Nat.choose] using rho_prime_pow_4m_sub_1 19 1 5 (by decide) (by decide) (by decide)

theorem rho_23_23_eq : rho 23 23 = 6325 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  simpa [Nat.choose] using rho_prime_pow_4m_sub_1 23 1 6 (by decide) (by decide) (by decide)

theorem rho_25_25_eq : rho 25 25 = 9072 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using rho_prime_pow_4m_add_1 5 2 6 (by decide) (by decide) (by decide)

theorem rho_27_27_eq : rho 27 27 = 12636 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Nat.choose] using rho_prime_pow_4m_sub_1 3 3 7 (by decide) (by decide) (by decide)

theorem rho_29_29_eq : rho 29 29 = 17150 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  simpa using rho_prime_pow_4m_add_1 29 1 7 (by decide) (by decide) (by decide)

theorem rho_31_31_eq : rho 31 31 = 22785 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  simpa [Nat.choose] using rho_prime_pow_4m_sub_1 31 1 8 (by decide) (by decide) (by decide)

end BoxFree
