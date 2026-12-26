import BoxFree.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Complete Resolution of Alm & Miller Problem 2 (Asymptotics of `m(n)` and `ρ(n, n)`)

We prove:
1. **Finite-`n` Iterated Cauchy–Schwarz Lower Bound** (for all `n ≥ 1`, `f : Coloring3D n n n`):
   `n^6 ≤ 128 * (8 * boxCount f + (n^6 - n^3 * (n - 1)^3))`.
2. **Exact Averaging Upper Bound** (for all `n ≥ 2`):
   `128 * mCube n ≤ (n.choose 2)^3`.
3. **Exact Asymptotic Limit (Resolution of Problem 2)**:
   `lim_{n → ∞} m(n) / C(n, 2)³ = 1 / 128`, hence `m(n) = (1/1024 - o(1)) n⁶`.
4. **2D Counterpart (Asymptotics of `ρ(n, n)` in Problem 4)**:
   `n^4 ≤ 8 * (4 * rectCount f + (n^4 - n^2 * (n - 1)^2))` and `8 * rho n n ≤ (n.choose 2)^2`,
   hence `lim_{n → ∞} ρ(n, n) / C(n, 2)² = 1 / 8`.
-/

namespace BoxFree

/-! ### Elementary Algebraic Inequalities -/

private lemma pow8_convex_int (a b : ℤ) : (a + b) ^ 8 ≤ 128 * (a ^ 8 + b ^ 8) := by
  have hid : 128 * (a ^ 8 + b ^ 8) - (a + b) ^ 8 =
      28 * (a + b) ^ 6 * (a - b) ^ 2 +
      70 * (a + b) ^ 4 * (a - b) ^ 4 +
      28 * (a + b) ^ 2 * (a - b) ^ 6 +
      (a - b) ^ 8 := by ring
  have hnn : (0 : ℤ) ≤ 28 * (a + b) ^ 6 * (a - b) ^ 2 +
      70 * (a + b) ^ 4 * (a - b) ^ 4 +
      28 * (a + b) ^ 2 * (a - b) ^ 6 +
      (a - b) ^ 8 := by positivity
  linarith

private lemma pow4_convex_int (a b : ℤ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have hid : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      6 * (a + b) ^ 2 * (a - b) ^ 2 + (a - b) ^ 4 := by ring
  have hnn : (0 : ℤ) ≤ 6 * (a + b) ^ 2 * (a - b) ^ 2 + (a - b) ^ 4 := by positivity
  linarith

/-- Indicator of color `col` in `ℤ`. -/
private def indCol (v col : Bool) : ℤ := if v = col then 1 else 0

private lemma indCol_nonneg (v col : Bool) : 0 ≤ indCol v col := by
  unfold indCol; split_ifs <;> decide

private lemma indCol_add_compl (v : Bool) : indCol v true + indCol v false = 1 := by
  cases v <;> decide

private lemma cs_sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℤ) * (f i) ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have : ∀ i ∈ s, 2 * f i * ∑ j ∈ s, f j = f i * (2 * ∑ j ∈ s, f j) := fun i _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul]; ring
    rw [h2]; ring
  linarith

/-! ### Part 1: Iterated Cauchy–Schwarz Lower Bound in 3D -/

/-- Monochromatic ordered 6-tuple count (including degenerate tuples) for color `col`. -/
private def homBox3D {n : ℕ} (f : Coloring3D n n n) (col : Bool) : ℤ :=
  ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n, ∑ z₁ : Fin n, ∑ z₂ : Fin n,
    (indCol (f x₁ y₁ z₁) col * indCol (f x₁ y₂ z₁) col *
     indCol (f x₂ y₁ z₁) col * indCol (f x₂ y₂ z₁) col) *
    (indCol (f x₁ y₁ z₂) col * indCol (f x₁ y₂ z₂) col *
     indCol (f x₂ y₁ z₂) col * indCol (f x₂ y₂ z₂) col)

/-- 2D rectangle homomorphism count on a fixed slice `z`. -/
private def homRect2D {n : ℕ} (g : Coloring2D n n) (col : Bool) : ℤ :=
  ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n,
    indCol (g x₁ y₁) col * indCol (g x₁ y₂) col *
    indCol (g x₂ y₁) col * indCol (g x₂ y₂) col

/-- 2D Cauchy–Schwarz: `(∑ x y, g x y)^4 ≤ n^4 * homRect2D g col`. -/
private lemma homRect2D_ge {n : ℕ} (g : Coloring2D n n) (col : Bool) :
    (∑ x : Fin n, ∑ y : Fin n, indCol (g x y) col) ^ 4 ≤
    (n : ℤ) ^ 4 * homRect2D g col := by
  let A : Fin n → Fin n → ℤ := fun y₁ y₂ => ∑ x : Fin n, indCol (g x y₁) col * indCol (g x y₂) col
  have hhom : homRect2D g col = ∑ y₁ : Fin n, ∑ y₂ : Fin n, (A y₁ y₂) ^ 2 := by
    unfold homRect2D A
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    calc ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n,
          indCol (g x₁ y₁) col * indCol (g x₁ y₂) col *
          indCol (g x₂ y₁) col * indCol (g x₂ y₂) col
        = ∑ x₁ : Fin n, ∑ y₁ : Fin n, ∑ x₂ : Fin n, ∑ y₂ : Fin n,
          indCol (g x₁ y₁) col * indCol (g x₁ y₂) col *
          indCol (g x₂ y₁) col * indCol (g x₂ y₂) col := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ y₁ : Fin n, ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ y₂ : Fin n,
          indCol (g x₁ y₁) col * indCol (g x₁ y₂) col *
          indCol (g x₂ y₁) col * indCol (g x₂ y₂) col := Finset.sum_comm
      _ = ∑ y₁ : Fin n, ∑ x₁ : Fin n, ∑ y₂ : Fin n, ∑ x₂ : Fin n,
          indCol (g x₁ y₁) col * indCol (g x₁ y₂) col *
          indCol (g x₂ y₁) col * indCol (g x₂ y₂) col := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ y₁ : Fin n, ∑ y₂ : Fin n, ∑ x₁ : Fin n, ∑ x₂ : Fin n,
          indCol (g x₁ y₁) col * indCol (g x₁ y₂) col *
          indCol (g x₂ y₁) col * indCol (g x₂ y₂) col := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ y₁ : Fin n, ∑ y₂ : Fin n, ∑ x₁ : Fin n, ∑ x₂ : Fin n,
          indCol (g x₁ y₁) col * indCol (g x₁ y₂) col *
          (indCol (g x₂ y₁) col * indCol (g x₂ y₂) col) := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
  -- Step 1: CS over Fin n × Fin n
  have hcs1 : (∑ y₁ : Fin n, ∑ y₂ : Fin n, A y₁ y₂) ^ 2 ≤
      (n : ℤ) ^ 2 * ∑ y₁ : Fin n, ∑ y₂ : Fin n, (A y₁ y₂) ^ 2 := by
    have h := cs_sq_sum_le (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p => A p.1 p.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Fintype.sum_prod_type] at h
    simpa [sq] using h
  -- Rewrite ∑ y₁ y₂, A y₁ y₂ = ∑ x, (∑ y, g x y)^2
  have hsumA : ∑ y₁ : Fin n, ∑ y₂ : Fin n, A y₁ y₂ =
      ∑ x : Fin n, (∑ y : Fin n, indCol (g x y) col) ^ 2 := by
    unfold A
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    calc ∑ y₁ : Fin n, ∑ y₂ : Fin n, ∑ x : Fin n, indCol (g x y₁) col * indCol (g x y₂) col
        = ∑ y₁ : Fin n, ∑ x : Fin n, ∑ y₂ : Fin n, indCol (g x y₁) col * indCol (g x y₂) col :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n, indCol (g x y₁) col * indCol (g x y₂) col :=
          Finset.sum_comm
  -- Step 2: CS over Fin n
  have hcs2 : (∑ x : Fin n, ∑ y : Fin n, indCol (g x y) col) ^ 2 ≤
      (n : ℤ) * ∑ x : Fin n, (∑ y : Fin n, indCol (g x y) col) ^ 2 := by
    have h := cs_sq_sum_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun x => ∑ y : Fin n, indCol (g x y) col)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hnn1 : 0 ≤ (∑ x : Fin n, ∑ y : Fin n, indCol (g x y) col) ^ 2 := sq_nonneg _
  have hsq : ((∑ x : Fin n, ∑ y : Fin n, indCol (g x y) col) ^ 2) ^ 2 ≤
      ((n : ℤ) * ∑ x : Fin n, (∑ y : Fin n, indCol (g x y) col) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hnn1 hcs2 2
  rw [hhom]
  rw [hsumA] at hcs1
  have hmul : (n : ℤ) ^ 2 * (∑ x : Fin n, (∑ y : Fin n, indCol (g x y) col) ^ 2) ^ 2 ≤
      (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 * ∑ y₁ : Fin n, ∑ y₂ : Fin n, (A y₁ y₂) ^ 2) :=
    mul_le_mul_of_nonneg_left hcs1 (sq_nonneg _)
  have heq1 : ((∑ x : Fin n, ∑ y : Fin n, indCol (g x y) col) ^ 2) ^ 2 =
      (∑ x : Fin n, ∑ y : Fin n, indCol (g x y) col) ^ 4 := by ring
  have heq2 : ((n : ℤ) * ∑ x : Fin n, (∑ y : Fin n, indCol (g x y) col) ^ 2) ^ 2 =
      (n : ℤ) ^ 2 * (∑ x : Fin n, (∑ y : Fin n, indCol (g x y) col) ^ 2) ^ 2 := by ring
  have heq3 : (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 * ∑ y₁ : Fin n, ∑ y₂ : Fin n, (A y₁ y₂) ^ 2) =
      (n : ℤ) ^ 4 * ∑ y₁ : Fin n, ∑ y₂ : Fin n, (A y₁ y₂) ^ 2 := by ring
  linarith

/-- 3D Cauchy–Schwarz: `(∑ x y z, f x y z)^8 ≤ n^18 * homBox3D f col`. -/
private lemma homBox3D_ge {n : ℕ} (f : Coloring3D n n n) (col : Bool) :
    (∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n, indCol (f x y z) col) ^ 8 ≤
    (n : ℤ) ^ 18 * homBox3D f col := by
  let B : ((Fin n × Fin n) × (Fin n × Fin n)) → ℤ := fun q =>
    ∑ z : Fin n,
      indCol (f q.1.1 q.2.1 z) col * indCol (f q.1.1 q.2.2 z) col *
      indCol (f q.1.2 q.2.1 z) col * indCol (f q.1.2 q.2.2 z) col
  have hhom : homBox3D f col = ∑ q : (Fin n × Fin n) × (Fin n × Fin n), (B q) ^ 2 := by
    unfold homBox3D B
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))))
  -- Step 1: CS over (Fin n × Fin n) × (Fin n × Fin n)
  have hcs1 : (∑ q : (Fin n × Fin n) × (Fin n × Fin n), B q) ^ 2 ≤
      (n : ℤ) ^ 4 * homBox3D f col := by
    rw [hhom]
    have h := cs_sq_sum_le
      (s := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n)))) (f := B)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
    have hpow : ((n : ℤ) * (n : ℤ)) * ((n : ℤ) * (n : ℤ)) = (n : ℤ) ^ 4 := by ring
    rwa [hpow] at h
  -- Rewrite ∑ q, B q = ∑ z, homRect2D (layer f z) col
  have hsumB : ∑ q : (Fin n × Fin n) × (Fin n × Fin n), B q =
      ∑ z : Fin n, homRect2D (layer f z) col := by
    unfold B homRect2D layer
    simp only [Fintype.sum_prod_type]
    calc ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n, ∑ z : Fin n,
          indCol (f x₁ y₁ z) col * indCol (f x₁ y₂ z) col *
          indCol (f x₂ y₁ z) col * indCol (f x₂ y₂ z) col
        = ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ y₁ : Fin n, ∑ z : Fin n, ∑ y₂ : Fin n,
          indCol (f x₁ y₁ z) col * indCol (f x₁ y₂ z) col *
          indCol (f x₂ y₁ z) col * indCol (f x₂ y₂ z) col :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
      _ = ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ z : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n,
          indCol (f x₁ y₁ z) col * indCol (f x₁ y₂ z) col *
          indCol (f x₂ y₁ z) col * indCol (f x₂ y₂ z) col :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ x₁ : Fin n, ∑ z : Fin n, ∑ x₂ : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n,
          indCol (f x₁ y₁ z) col * indCol (f x₁ y₂ z) col *
          indCol (f x₂ y₁ z) col * indCol (f x₂ y₂ z) col :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ z : Fin n, ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ y₁ : Fin n, ∑ y₂ : Fin n,
          indCol (f x₁ y₁ z) col * indCol (f x₁ y₂ z) col *
          indCol (f x₂ y₁ z) col * indCol (f x₂ y₂ z) col := Finset.sum_comm
  -- Step 2: slice-wise 2D bound summed over z
  let s : Fin n → ℤ := fun z => ∑ x : Fin n, ∑ y : Fin n, indCol (f x y z) col
  have hs4 : ∑ z : Fin n, (s z) ^ 4 ≤ (n : ℤ) ^ 4 * ∑ z : Fin n, homRect2D (layer f z) col := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _ => homRect2D_ge (layer f z) col)
  -- Step 3: two applications of CS over z
  have hcs2 : (∑ z : Fin n, s z) ^ 2 ≤ (n : ℤ) * ∑ z : Fin n, (s z) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      cs_sq_sum_le (s := (Finset.univ : Finset (Fin n))) (f := s)
  have hcs3 : (∑ z : Fin n, (s z) ^ 2) ^ 2 ≤ (n : ℤ) * ∑ z : Fin n, (s z) ^ 4 := by
    have h := cs_sq_sum_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun z => (s z) ^ 2)
    have hp4 : ∀ z : Fin n, ((s z) ^ 2) ^ 2 = (s z) ^ 4 := fun z => by ring
    simp only [hp4, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hS4 : (∑ z : Fin n, s z) ^ 4 ≤ (n : ℤ) ^ 7 * ∑ z : Fin n, homRect2D (layer f z) col := by
    have hsq1 : ((∑ z : Fin n, s z) ^ 2) ^ 2 ≤ ((n : ℤ) * ∑ z : Fin n, (s z) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs2 2
    have h1 : (n : ℤ) ^ 2 * (∑ z : Fin n, (s z) ^ 2) ^ 2 ≤
        (n : ℤ) ^ 2 * ((n : ℤ) * ∑ z : Fin n, (s z) ^ 4) :=
      mul_le_mul_of_nonneg_left hcs3 (sq_nonneg _)
    have h2 : (n : ℤ) ^ 3 * ∑ z : Fin n, (s z) ^ 4 ≤
        (n : ℤ) ^ 3 * ((n : ℤ) ^ 4 * ∑ z : Fin n, homRect2D (layer f z) col) :=
      mul_le_mul_of_nonneg_left hs4 (by positivity)
    have ha : ((∑ z : Fin n, s z) ^ 2) ^ 2 = (∑ z : Fin n, s z) ^ 4 := by ring
    have hb : ((n : ℤ) * ∑ z : Fin n, (s z) ^ 2) ^ 2 =
        (n : ℤ) ^ 2 * (∑ z : Fin n, (s z) ^ 2) ^ 2 := by ring
    have hc : (n : ℤ) ^ 2 * ((n : ℤ) * ∑ z : Fin n, (s z) ^ 4) =
        (n : ℤ) ^ 3 * ∑ z : Fin n, (s z) ^ 4 := by ring
    have hd : (n : ℤ) ^ 3 * ((n : ℤ) ^ 4 * ∑ z : Fin n, homRect2D (layer f z) col) =
        (n : ℤ) ^ 7 * ∑ z : Fin n, homRect2D (layer f z) col := by ring
    linarith
  -- Step 4: square hS4 and combine with hcs1
  have hS8 : ((∑ z : Fin n, s z) ^ 4) ^ 2 ≤
      ((n : ℤ) ^ 7 * ∑ z : Fin n, homRect2D (layer f z) col) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hS4 2
  rw [hsumB] at hcs1
  have hfin : (n : ℤ) ^ 14 * (∑ z : Fin n, homRect2D (layer f z) col) ^ 2 ≤
      (n : ℤ) ^ 14 * ((n : ℤ) ^ 4 * homBox3D f col) :=
    mul_le_mul_of_nonneg_left hcs1 (by positivity)
  have he1 : ((∑ z : Fin n, s z) ^ 4) ^ 2 = (∑ z : Fin n, s z) ^ 8 := by ring
  have he2 : ((n : ℤ) ^ 7 * ∑ z : Fin n, homRect2D (layer f z) col) ^ 2 =
      (n : ℤ) ^ 14 * (∑ z : Fin n, homRect2D (layer f z) col) ^ 2 := by ring
  have he3 : (n : ℤ) ^ 14 * ((n : ℤ) ^ 4 * homBox3D f col) = (n : ℤ) ^ 18 * homBox3D f col := by ring
  linarith

/-- Total monochromatic ordered 6-tuples (both colors) is at least `n⁶ / 128`. -/
private lemma homBox3D_sum_ge {n : ℕ} (hn : 1 ≤ n) (f : Coloring3D n n n) :
    (n : ℤ) ^ 6 ≤ 128 * (homBox3D f true + homBox3D f false) := by
  let St : ℤ := ∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n, indCol (f x y z) true
  let Sf : ℤ := ∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n, indCol (f x y z) false
  have htot : St + Sf = (n : ℤ) ^ 3 := by
    dsimp only [St, Sf]
    simp_rw [← Finset.sum_add_distrib, indCol_add_compl, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have ht := homBox3D_ge f true
  have hf := homBox3D_ge f false
  have hconv := pow8_convex_int St Sf
  rw [htot] at hconv
  have h1 : (n : ℤ) ^ 24 ≤ (n : ℤ) ^ 18 * (128 * (homBox3D f true + homBox3D f false)) := by
    have hp : ((n : ℤ) ^ 3) ^ 8 = (n : ℤ) ^ 24 := by ring
    linarith
  have hpos : (0 : ℤ) < (n : ℤ) ^ 18 := by positivity
  have h2 : (n : ℤ) ^ 18 * (n : ℤ) ^ 6 = (n : ℤ) ^ 24 := by ring
  rw [← h2] at h1
  exact le_of_mul_le_mul_left h1 hpos

/-- Distinct ordered pairs in `Fin n` have cardinality `n * (n - 1)`. -/
private def neqPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

private lemma card_neqPairs (n : ℕ) : (neqPairs n).card = n * (n - 1) := by
  have hsplit : neqPairs n = orderedPairs n ∪ (orderedPairs n).image Prod.swap := by
    ext p
    simp only [neqPairs, orderedPairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact hlt
      · right; exact ⟨p.2, p.1, hgt, rfl⟩
    · rintro (hlt | ⟨a, b, hlt, heq⟩)
      · exact ne_of_lt hlt
      · cases p; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact ne_of_gt hlt
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective, card_orderedPairs]
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rw [← Nat.choose_two_right] at h2
    omega
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk] at hp1 hp2
    rcases hp2 with ⟨a, b, hlt, heq⟩
    cases p; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; dsimp only at hp1; omega

/-- Relating `homBox3D f true + homBox3D f false` to `8 * boxCount f` plus degenerate tuples. -/
private lemma homBox3D_sum_le {n : ℕ} (f : Coloring3D n n n) :
    homBox3D f true + homBox3D f false ≤
    8 * (boxCount f : ℤ) + ((n : ℤ) ^ 6 - (n : ℤ) ^ 3 * ((n - 1 : ℕ) : ℤ) ^ 3) := by
  -- Express homBox3D true + homBox3D false as cardinality of all monochromatic 6-tuples
  let T6 := (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)
  let isMono6 : T6 → Prop := fun t =>
    let (x₁, x₂) := t.1
    let (y₁, y₂) := t.2.1
    let (z₁, z₂) := t.2.2
    f x₁ y₁ z₂ = f x₁ y₁ z₁ ∧ f x₁ y₂ z₁ = f x₁ y₁ z₁ ∧ f x₁ y₂ z₂ = f x₁ y₁ z₁ ∧
    f x₂ y₁ z₁ = f x₁ y₁ z₁ ∧ f x₂ y₁ z₂ = f x₁ y₁ z₁ ∧ f x₂ y₂ z₁ = f x₁ y₁ z₁ ∧
    f x₂ y₂ z₂ = f x₁ y₁ z₁
  have hterm : ∀ t : T6,
      (indCol (f t.1.1 t.2.1.1 t.2.2.1) true * indCol (f t.1.1 t.2.1.2 t.2.2.1) true *
       indCol (f t.1.2 t.2.1.1 t.2.2.1) true * indCol (f t.1.2 t.2.1.2 t.2.2.1) true) *
      (indCol (f t.1.1 t.2.1.1 t.2.2.2) true * indCol (f t.1.1 t.2.1.2 t.2.2.2) true *
       indCol (f t.1.2 t.2.1.1 t.2.2.2) true * indCol (f t.1.2 t.2.1.2 t.2.2.2) true) +
      (indCol (f t.1.1 t.2.1.1 t.2.2.1) false * indCol (f t.1.1 t.2.1.2 t.2.2.1) false *
       indCol (f t.1.2 t.2.1.1 t.2.2.1) false * indCol (f t.1.2 t.2.1.2 t.2.2.1) false) *
      (indCol (f t.1.1 t.2.1.1 t.2.2.2) false * indCol (f t.1.1 t.2.1.2 t.2.2.2) false *
       indCol (f t.1.2 t.2.1.1 t.2.2.2) false * indCol (f t.1.2 t.2.1.2 t.2.2.2) false) =
      if isMono6 t then 1 else 0 := by
    intro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩
    dsimp only [isMono6, indCol]
    cases f x₁ y₁ z₁ <;> cases f x₁ y₁ z₂ <;> cases f x₁ y₂ z₁ <;> cases f x₁ y₂ z₂ <;>
    cases f x₂ y₁ z₁ <;> cases f x₂ y₁ z₂ <;> cases f x₂ y₂ z₁ <;> cases f x₂ y₂ z₂ <;> decide
  have hsum_eq : homBox3D f true + homBox3D f false =
      ((Finset.univ.filter (fun t : T6 => isMono6 t)).card : ℤ) := by
    unfold homBox3D
    have h1 : ∀ (g : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℤ),
        (∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, ∑ z₁, ∑ z₂, g x₁ x₂ y₁ y₂ z₁ z₂) =
        ∑ t : T6, g t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 := by
      intro g; dsimp only [T6]; simp only [Fintype.sum_prod_type]
    rw [h1, h1, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_boole]
  rw [hsum_eq]
  -- Partition Finset.univ of T6 into non-degenerate (neqPairs × neqPairs × neqPairs) and degenerate
  let nondeg : Finset T6 := neqPairs n ×ˢ (neqPairs n ×ˢ neqPairs n)
  let monoAll : Finset T6 := Finset.univ.filter isMono6
  have hsplit_card : monoAll.card =
      (monoAll.filter (fun t => t ∈ nondeg)).card +
      (monoAll.filter (fun t => t ∉ nondeg)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; by_cases h : t ∈ nondeg <;> simp [h]
    · rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h2 h1
  -- Degenerate mono tuples ≤ total degenerate tuples = n^6 - (n*(n-1))^3
  have hdeg_le : (monoAll.filter (fun t => t ∉ nondeg)).card ≤
      n ^ 6 - (n * (n - 1)) ^ 3 := by
    have hsub : monoAll.filter (fun t => t ∉ nondeg) ⊆ Finset.univ \ nondeg := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at ht ⊢
      exact ht.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hle
    have htot : (Finset.univ : Finset T6).card = n ^ 6 := by
      simp [T6, Fintype.card_prod, Fintype.card_fin]; ring
    have hnd : nondeg.card = (n * (n - 1)) ^ 3 := by
      dsimp only [nondeg]
      rw [Finset.card_product, Finset.card_product, card_neqPairs]; ring
    omega
  -- Non-degenerate mono tuples = 8 * boxCount f (8-to-1 map by sorting each pair)
  have hnd_eq : (monoAll.filter (fun t => t ∈ nondeg)).card = 8 * boxCount f := by
    let boxes := ((orderedPairs n ×ˢ orderedPairs n) ×ˢ orderedPairs n).filter
      (fun q => IsMonoBox f q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
    change _ = 8 * boxes.card
    -- Explicit bijection with (Bool × Bool × Bool) × boxes
    have h8 : 8 * boxes.card = ((Finset.univ : Finset (Bool × Bool × Bool)) ×ˢ boxes).card := by
      rw [Finset.card_product, Finset.card_univ]
      simp [Fintype.card_prod, Fintype.card_bool]
    rw [h8]
    let orient : Bool → Fin n × Fin n → Fin n × Fin n := fun b p => if b then p else (p.2, p.1)
    refine Finset.card_bij
      (fun (t : T6) _ =>
        ((decide (t.1.1 < t.1.2), decide (t.2.1.1 < t.2.1.2), decide (t.2.2.1 < t.2.2.2)),
         ((orient (decide (t.1.1 < t.1.2)) t.1, orient (decide (t.2.1.1 < t.2.1.2)) t.2.1),
          orient (decide (t.2.2.1 < t.2.2.2)) t.2.2))) ?_ ?_ ?_
    · intro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨hm, hnd⟩
      rw [Finset.mem_filter] at hm
      dsimp only [nondeg] at hnd
      rw [Finset.mem_product, Finset.mem_product] at hnd
      simp only [neqPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
      rcases hnd with ⟨hx, hy, hz⟩
      have hm := hm.2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [boxes]
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, IsMonoBox, orient]
      dsimp only [isMono6] at hm
      rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases lt_or_gt_of_ne hx with hxo | hxo <;>
      rcases lt_or_gt_of_ne hy with hyo | hyo <;>
      rcases lt_or_gt_of_ne hz with hzo | hzo <;>
      simp_all [not_lt_of_gt]
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Prod.mk.injEq, orient] at heq
      rcases heq with ⟨⟨hb1, hb2, hb3⟩, ⟨⟨hp1, hp2⟩, hp3⟩⟩
      cases t₁ with | mk a₁ bc₁ => cases bc₁ with | mk b₁ c₁ =>
      cases t₂ with | mk a₂ bc₂ => cases bc₂ with | mk b₂ c₂ =>
      cases a₁; cases b₁; cases c₁; cases a₂; cases b₂; cases c₂
      dsimp only at hb1 hb2 hb3 hp1 hp2 hp3
      rw [hb1] at hp1; rw [hb2] at hp2; rw [hb3] at hp3
      split_ifs at hp1 <;> split_ifs at hp2 <;> split_ifs at hp3 <;>
      · simp only [Prod.mk.injEq] at hp1 hp2 hp3
        rcases hp1 with ⟨rfl, rfl⟩; rcases hp2 with ⟨rfl, rfl⟩; rcases hp3 with ⟨rfl, rfl⟩; rfl
    · intro ⟨⟨bx, by_, bz⟩, ⟨⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩, ⟨z₁, z₂⟩⟩⟩ hmem
      rw [Finset.mem_product] at hmem
      have hb := hmem.2
      rw [Finset.mem_filter] at hb
      rcases hb.2 with ⟨hx, hy, hz, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨(orient bx (x₁, x₂), orient by_ (y₁, y₂), orient bz (z₁, z₂)), ?_, ?_⟩
      · dsimp only [monoAll, nondeg]
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        simp only [neqPairs, Finset.mem_filter, Finset.mem_univ, true_and, orient, isMono6]
        cases bx <;> cases by_ <;> cases bz <;>
        simp_all [ne_of_lt, ne_of_gt]
      · simp only [orient]
        cases bx <;> cases by_ <;> cases bz <;>
        simp [hx, hy, hz, not_lt_of_gt hx, not_lt_of_gt hy, not_lt_of_gt hz]
  have hle_nat : monoAll.card ≤ 8 * boxCount f + (n ^ 6 - (n * (n - 1)) ^ 3) := by omega
  have hsub_le : (n * (n - 1)) ^ 3 ≤ n ^ 6 := by
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    calc (n * (n - 1)) ^ 3 ≤ (n * n) ^ 3 := Nat.pow_le_pow_left this 3
      _ = n ^ 6 := by ring
  have hcast : ((8 * boxCount f + (n ^ 6 - (n * (n - 1)) ^ 3) : ℕ) : ℤ) =
      8 * (boxCount f : ℤ) + ((n : ℤ) ^ 6 - (n : ℤ) ^ 3 * ((n - 1 : ℕ) : ℤ) ^ 3) := by
    push_cast [Nat.cast_sub hsub_le]; ring
  rw [← hcast]
  exact_mod_cast hle_nat

/-- **Finite-`n` Explicit Lower Bound on `m(n)`**: for every `n ≥ 1`,
`n^6 ≤ 128 * (8 * mCube n + (n^6 - (n * (n - 1))^3))`. -/
theorem mCube_finite_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ^ 6 ≤ 128 * (8 * (mCube n : ℤ) + ((n : ℤ) ^ 6 - (n : ℤ) ^ 3 * ((n - 1 : ℕ) : ℤ) ^ 3)) := by
  rcases exists_coloring3D_boxCount_eq_mCube n with ⟨f, hf⟩
  have h1 := homBox3D_sum_ge hn f
  have h2 := homBox3D_sum_le f
  rw [hf] at h2
  linarith

/-! ### Part 2: Exact Averaging Upper Bound `128 * m(n) ≤ C(n, 2)³` -/

/-- Exact count of 3D colorings making a fixed box monochromatic: `2 * 2^(n³ - 8)`. -/
private lemma card_colorings_mono_box {n : ℕ}
    (x₁ x₂ y₁ y₂ z₁ z₂ : Fin n) (hx : x₁ < x₂) (hy : y₁ < y₂) (hz : z₁ < z₂) :
    128 * (Finset.univ.filter (fun f : Coloring3D n n n =>
      IsMonoBox f x₁ x₂ y₁ y₂ z₁ z₂)).card =
    Fintype.card (Coloring3D n n n) := by
  classical
  let V := Fin n × Fin n × Fin n
  let corners : Finset V :=
    {(x₁, y₁, z₁), (x₁, y₁, z₂), (x₁, y₂, z₁), (x₁, y₂, z₂),
     (x₂, y₁, z₁), (x₂, y₁, z₂), (x₂, y₂, z₁), (x₂, y₂, z₂)}
  have hcard_c : corners.card = 8 := by
    have heq : corners = ({x₁, x₂} : Finset (Fin n)) ×ˢ (({y₁, y₂} : Finset (Fin n)) ×ˢ ({z₁, z₂} : Finset (Fin n))) := by
      ext ⟨x, y, z⟩
      simp only [corners, Finset.mem_insert, Finset.mem_singleton]
      rw [Finset.mem_product, Finset.mem_product]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      change ((x, y, z) = (x₁, y₁, z₁) ∨ (x, y, z) = (x₁, y₁, z₂) ∨
              (x, y, z) = (x₁, y₂, z₁) ∨ (x, y, z) = (x₁, y₂, z₂) ∨
              (x, y, z) = (x₂, y₁, z₁) ∨ (x, y, z) = (x₂, y₁, z₂) ∨
              (x, y, z) = (x₂, y₂, z₁) ∨ (x, y, z) = (x₂, y₂, z₂)) ↔ _
      simp only [Prod.mk.injEq]; tauto
    rw [heq, Finset.card_product, Finset.card_product,
        Finset.card_pair (ne_of_lt hx), Finset.card_pair (ne_of_lt hy), Finset.card_pair (ne_of_lt hz)]
  -- Equivalence between Coloring3D n n n and (corners → Bool) × (cornersᶜ → Bool)
  let e1 : Coloring3D n n n ≃ (V → Bool) :=
    { toFun := fun f v => f v.1 v.2.1 v.2.2
      invFun := fun g x y z => g (x, y, z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : (V → Bool) ≃ ((v : corners) → Bool) × ((v : (cornersᶜ : Finset V)) → Bool) :=
    { toFun := fun g => (fun v => g v.1, fun v => g v.1)
      invFun := fun p v => if h : v ∈ corners then p.1 ⟨v, h⟩ else p.2 ⟨v, Finset.mem_compl.mpr h⟩
      left_inv := fun g => by ext v; by_cases h : v ∈ corners <;> simp [h]
      right_inv := fun ⟨p1, p2⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · have hn : v ∉ corners := Finset.mem_compl.mp hv
          simp [hn] }
  let e := e1.trans e2
  have hmono_iff : ∀ f : Coloring3D n n n,
      IsMonoBox f x₁ x₂ y₁ y₂ z₁ z₂ ↔
      ∃ col : Bool, (e f).1 = fun _ => col := by
    intro f
    constructor
    · intro hb
      refine ⟨f x₁ y₁ z₁, ?_⟩
      ext ⟨v, hv⟩
      rcases hb with ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7⟩
      simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [e, e1, e2, h1, h2, h3, h4, h5, h6, h7]
    · rintro ⟨col, hcol⟩
      have hval : ∀ v (hv : v ∈ corners), f v.1 v.2.1 v.2.2 = col := by
        intro v hv
        have := congrFun hcol ⟨v, hv⟩
        simpa [e, e1, e2] using this
      have h000 := hval (x₁, y₁, z₁) (by simp [corners])
      refine ⟨hx, hy, hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hval (x₁, y₁, z₂) (by simp [corners]), h000]
      · rw [hval (x₁, y₂, z₁) (by simp [corners]), h000]
      · rw [hval (x₁, y₂, z₂) (by simp [corners]), h000]
      · rw [hval (x₂, y₁, z₁) (by simp [corners]), h000]
      · rw [hval (x₂, y₁, z₂) (by simp [corners]), h000]
      · rw [hval (x₂, y₂, z₁) (by simp [corners]), h000]
      · rw [hval (x₂, y₂, z₂) (by simp [corners]), h000]
  have hcard_mono : (Finset.univ.filter (fun f : Coloring3D n n n =>
      IsMonoBox f x₁ x₂ y₁ y₂ z₁ z₂)).card =
      2 * Fintype.card ((v : (cornersᶜ : Finset V)) → Bool) := by
    let target : Finset (Bool × ((v : (cornersᶜ : Finset V)) → Bool)) := Finset.univ
    have htc : target.card = 2 * Fintype.card ((v : (cornersᶜ : Finset V)) → Bool) := by
      simp [target, Fintype.card_prod, Fintype.card_bool]
    rw [← htc]
    refine Finset.card_bij (fun f _ => (f x₁ y₁ z₁, (e f).2)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      rcases (hmono_iff f₁).mp hf₁ with ⟨c₁, hc₁⟩
      rcases (hmono_iff f₂).mp hf₂ with ⟨c₂, hc₂⟩
      simp only [Prod.mk.injEq] at heq
      have h1 : f₁ x₁ y₁ z₁ = c₁ := by
        simpa [e, e1, e2] using congrFun hc₁ ⟨(x₁, y₁, z₁), by simp [corners]⟩
      have h2 : f₂ x₁ y₁ z₁ = c₂ := by
        simpa [e, e1, e2] using congrFun hc₂ ⟨(x₁, y₁, z₁), by simp [corners]⟩
      have hc : c₁ = c₂ := by rw [← h1, ← h2, heq.1]
      apply e.injective
      exact Prod.ext (by rw [hc₁, hc₂, hc]) heq.2
    · intro ⟨col, rest⟩ _
      refine ⟨e.symm (fun _ => col, rest), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmono_iff]; exact ⟨col, by simp⟩
      · refine Prod.ext ?_ (by simp)
        have hmem : (x₁, y₁, z₁) ∈ corners := by simp [corners]
        change (e.symm (fun _ => col, rest)) x₁ y₁ z₁ = col
        simp [e, e1, e2, hmem]
  have hcard_tot : Fintype.card (Coloring3D n n n) =
      256 * Fintype.card ((v : (cornersᶜ : Finset V)) → Bool) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, hcard_c]
    norm_num
  rw [hcard_mono, hcard_tot]
  ring

/-- **Exact Upper Bound on `m(n)`**: for all `n : ℕ`, `128 * mCube n ≤ (n.choose 2)³`. -/
theorem mCube_upper_bound (n : ℕ) : 128 * mCube n ≤ (n.choose 2) ^ 3 := by
  classical
  have hsum : 128 * ∑ f : Coloring3D n n n, boxCount f =
      Fintype.card (Coloring3D n n n) * (n.choose 2) ^ 3 := by
    simp_rw [boxCount, Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ q ∈ (orderedPairs n ×ˢ orderedPairs n) ×ˢ orderedPairs n,
        128 * (∑ f : Coloring3D n n n,
          if IsMonoBox f q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2 then 1 else 0) =
        Fintype.card (Coloring3D n n n) := by
      intro q hq
      rw [Finset.mem_product, Finset.mem_product] at hq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [← Finset.card_filter]
      exact card_colorings_mono_box q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2 hq.1.1 hq.1.2 hq.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, Finset.card_product,
        card_orderedPairs, smul_eq_mul]
    ring
  have hle : Fintype.card (Coloring3D n n n) * (128 * mCube n) ≤
      128 * ∑ f : Coloring3D n n n, boxCount f := by
    rw [Finset.mul_sum]
    calc Fintype.card (Coloring3D n n n) * (128 * mCube n)
        = ∑ _f : Coloring3D n n n, 128 * mCube n := by simp
      _ ≤ ∑ f : Coloring3D n n n, 128 * boxCount f :=
          Finset.sum_le_sum (fun f _ => Nat.mul_le_mul_left 128 (mCube_le f))
  rw [hsum] at hle
  have hpos : 0 < Fintype.card (Coloring3D n n n) := Fintype.card_pos
  exact Nat.le_of_mul_le_mul_left hle hpos

/-! ### Part 3: Resolution of Problem 2 — Exact Limit `m(n) / C(n, 2)³ → 1 / 128` -/

/-- **Main Theorem (Resolution of Alm & Miller Problem 2)**:
`lim_{n → ∞} m(n) / C(n, 2)³ = 1 / 128`, so `m(n) = (1/1024 - o(1)) n⁶`. -/
theorem tendsto_mCube_density :
    Filter.Tendsto (fun n : ℕ => (mCube n : ℝ) / ((n.choose 2 : ℝ) ^ 3))
      Filter.atTop (nhds ((1 : ℝ) / 128)) := by
  have hub : ∀ᶠ n : ℕ in Filter.atTop,
      (mCube n : ℝ) / ((n.choose 2 : ℝ) ^ 3) ≤ (1 : ℝ) / 128 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hpos : (0 : ℝ) < (n.choose 2 : ℝ) ^ 3 := by
      have : 0 < n.choose 2 := Nat.choose_pos hn; positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 128)]
    have hnat : (128 * mCube n : ℝ) ≤ ((n.choose 2 : ℝ) ^ 3) := by
      exact_mod_cast mCube_upper_bound n
    linarith
  have hlb : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / 128 - 12 / ((n : ℝ) - 1) ≤ (mCube n : ℝ) / ((n.choose 2 : ℝ) ^ 3) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hfin := mCube_finite_lower_bound n (by omega)
    have hfinR : (n : ℝ) ^ 6 ≤
        128 * (8 * (mCube n : ℝ) + ((n : ℝ) ^ 6 - (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3)) := by
      have hm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hm1] at hfin
      exact_mod_cast hfin
    have hch : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      rw [← Nat.choose_two_right] at h2
      have h2r : (2 * n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      have hm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [Nat.cast_mul, hm1] at h2r
      exact_mod_cast h2r
    have hdenom : 8 * (n.choose 2 : ℝ) ^ 3 = (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 := by
      have : (2 * (n.choose 2 : ℝ)) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1)) ^ 3 := by rw [hch]
      linarith [show (2 * (n.choose 2 : ℝ)) ^ 3 = 8 * (n.choose 2 : ℝ) ^ 3 by ring,
                show ((n : ℝ) * ((n : ℝ) - 1)) ^ 3 = (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 by ring]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) ^ 3 := by
      have : 0 < n.choose 2 := Nat.choose_pos hn; positivity
    -- Clear denominators: multiply both sides by 128 * (n - 1) * C(n,2)^3 > 0
    have hmul_goal : ((1 : ℝ) / 128 - 12 / ((n : ℝ) - 1)) * (n.choose 2 : ℝ) ^ 3 ≤ (mCube n : ℝ) := by
      have hstep1 : (n : ℝ) ^ 6 - 128 * ((n : ℝ) ^ 6 - (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3) ≤
          1024 * (mCube n : ℝ) := by linarith
      have hstep2 : (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 ≤ (n : ℝ) ^ 6 := by
        have : ((n : ℝ) - 1) ^ 3 ≤ (n : ℝ) ^ 3 := by
          gcongr; linarith
        nlinarith [pow_nonneg (le_of_lt hn_pos) 3]
      have hpoly : (n : ℝ) ^ 3 - ((n : ℝ) - 1) ^ 3 ≤ 12 * ((n : ℝ) - 1) ^ 2 := by
        have hdiff : 12 * ((n : ℝ) - 1) ^ 2 - ((n : ℝ) ^ 3 - ((n : ℝ) - 1) ^ 3) =
            9 * ((n : ℝ) - 2) ^ 2 + 15 * ((n : ℝ) - 2) + 5 := by ring
        nlinarith [sq_nonneg ((n : ℝ) - 2)]
      have hpoly2 : (n : ℝ) ^ 6 - (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 ≤
          12 * (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 2 := by
        have : (n : ℝ) ^ 6 - (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 =
            (n : ℝ) ^ 3 * ((n : ℝ) ^ 3 - ((n : ℝ) - 1) ^ 3) := by ring
        rw [this]
        nlinarith [pow_nonneg (le_of_lt hn_pos) 3]
      have hstep3 : (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 - 128 * 12 * (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 2 ≤
          1024 * (mCube n : ℝ) := by linarith
      have hrew : ((1 : ℝ) / 128 - 12 / ((n : ℝ) - 1)) * (n.choose 2 : ℝ) ^ 3 =
          ((n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 - 128 * 12 * (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 2) / 1024 := by
        have h1 : (n.choose 2 : ℝ) ^ 3 = (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 3 / 8 := by linarith
        rw [h1]
        field_simp [ne_of_gt hn1_pos]
        ring
      rw [hrew]; linarith
    exact (le_div_iff₀ hch_pos).mpr hmul_goal
  have hlow_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / 128 - 12 / ((n : ℝ) - 1))
      Filter.atTop (nhds ((1 : ℝ) / 128)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (12 : ℝ) / ((n : ℝ) - 1)) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 1) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hsub
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlb hub

/-! ### Part 4: 2D Counterpart (Problem 4 Asymptotics: `ρ(n, n) / C(n, 2)² → 1 / 8`) -/

/-- Total monochromatic ordered 4-tuples (both colors) is at least `n⁴ / 8`. -/
private lemma homRect2D_sum_ge {n : ℕ} (hn : 1 ≤ n) (f : Coloring2D n n) :
    (n : ℤ) ^ 4 ≤ 8 * (homRect2D f true + homRect2D f false) := by
  let St : ℤ := ∑ x : Fin n, ∑ y : Fin n, indCol (f x y) true
  let Sf : ℤ := ∑ x : Fin n, ∑ y : Fin n, indCol (f x y) false
  have htot : St + Sf = (n : ℤ) ^ 2 := by
    dsimp only [St, Sf]
    simp_rw [← Finset.sum_add_distrib, indCol_add_compl, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have ht := homRect2D_ge f true
  have hf := homRect2D_ge f false
  have hconv := pow4_convex_int St Sf
  rw [htot] at hconv
  have h1 : (n : ℤ) ^ 8 ≤ (n : ℤ) ^ 4 * (8 * (homRect2D f true + homRect2D f false)) := by
    have hp : ((n : ℤ) ^ 2) ^ 4 = (n : ℤ) ^ 8 := by ring
    linarith
  have hpos : (0 : ℤ) < (n : ℤ) ^ 4 := by positivity
  have h2 : (n : ℤ) ^ 4 * (n : ℤ) ^ 4 = (n : ℤ) ^ 8 := by ring
  rw [← h2] at h1
  exact le_of_mul_le_mul_left h1 hpos

private lemma homRect2D_sum_le {n : ℕ} (f : Coloring2D n n) :
    homRect2D f true + homRect2D f false ≤
    4 * (rectCount f : ℤ) + ((n : ℤ) ^ 4 - (n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) ^ 2) := by
  let T4 := (Fin n × Fin n) × (Fin n × Fin n)
  let isMono4 : T4 → Prop := fun t =>
    f t.1.1 t.2.2 = f t.1.1 t.2.1 ∧ f t.1.2 t.2.1 = f t.1.1 t.2.1 ∧ f t.1.2 t.2.2 = f t.1.1 t.2.1
  have hterm : ∀ t : T4,
      indCol (f t.1.1 t.2.1) true * indCol (f t.1.1 t.2.2) true *
      indCol (f t.1.2 t.2.1) true * indCol (f t.1.2 t.2.2) true +
      indCol (f t.1.1 t.2.1) false * indCol (f t.1.1 t.2.2) false *
      indCol (f t.1.2 t.2.1) false * indCol (f t.1.2 t.2.2) false =
      if isMono4 t then 1 else 0 := by
    intro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    dsimp only [isMono4, indCol]
    cases f x₁ y₁ <;> cases f x₁ y₂ <;> cases f x₂ y₁ <;> cases f x₂ y₂ <;> decide
  have hsum_eq : homRect2D f true + homRect2D f false =
      ((Finset.univ.filter (fun t : T4 => isMono4 t)).card : ℤ) := by
    unfold homRect2D
    have h1 : ∀ (g : Fin n → Fin n → Fin n → Fin n → ℤ),
        (∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, g x₁ x₂ y₁ y₂) = ∑ t : T4, g t.1.1 t.1.2 t.2.1 t.2.2 := by
      intro g; dsimp only [T4]; simp only [Fintype.sum_prod_type]
    rw [h1, h1, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_boole]
  rw [hsum_eq]
  let nondeg : Finset T4 := neqPairs n ×ˢ neqPairs n
  let monoAll : Finset T4 := Finset.univ.filter isMono4
  have hsplit_card : monoAll.card =
      (monoAll.filter (fun t => t ∈ nondeg)).card +
      (monoAll.filter (fun t => t ∉ nondeg)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; by_cases h : t ∈ nondeg <;> simp [h]
    · rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h2 h1
  have hdeg_le : (monoAll.filter (fun t => t ∉ nondeg)).card ≤ n ^ 4 - (n * (n - 1)) ^ 2 := by
    have hsub : monoAll.filter (fun t => t ∉ nondeg) ⊆ Finset.univ \ nondeg := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at ht ⊢
      exact ht.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hle
    have htot : (Finset.univ : Finset T4).card = n ^ 4 := by
      simp [T4, Fintype.card_prod, Fintype.card_fin]; ring
    have hnd : nondeg.card = (n * (n - 1)) ^ 2 := by
      dsimp only [nondeg]
      rw [Finset.card_product, card_neqPairs]; ring
    omega
  have hnd_eq : (monoAll.filter (fun t => t ∈ nondeg)).card = 4 * rectCount f := by
    let rects := (orderedPairs n ×ˢ orderedPairs n).filter
      (fun q => IsMonoRect f q.1.1 q.1.2 q.2.1 q.2.2)
    change _ = 4 * rects.card
    have h4 : 4 * rects.card = ((Finset.univ : Finset (Bool × Bool)) ×ˢ rects).card := by
      rw [Finset.card_product, Finset.card_univ]; simp [Fintype.card_prod, Fintype.card_bool]
    rw [h4]
    let orient : Bool → Fin n × Fin n → Fin n × Fin n := fun b p => if b then p else (p.2, p.1)
    refine Finset.card_bij
      (fun (t : T4) _ =>
        ((decide (t.1.1 < t.1.2), decide (t.2.1 < t.2.2)),
         (orient (decide (t.1.1 < t.1.2)) t.1, orient (decide (t.2.1 < t.2.2)) t.2))) ?_ ?_ ?_
    · intro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨hm, hnd⟩
      rw [Finset.mem_filter] at hm
      dsimp only [nondeg] at hnd
      rw [Finset.mem_product] at hnd
      simp only [neqPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
      rcases hnd with ⟨hx, hy⟩
      have hm := hm.2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [rects]
      rw [Finset.mem_filter, Finset.mem_product]
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, IsMonoRect, orient]
      dsimp only [isMono4] at hm
      rcases hm with ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne hx with hxo | hxo <;>
      rcases lt_or_gt_of_ne hy with hyo | hyo <;>
      simp_all [not_lt_of_gt]
    · intro t₁ _ t₂ _ heq
      simp only [Prod.mk.injEq, orient] at heq
      rcases heq with ⟨⟨hb1, hb2⟩, ⟨hp1, hp2⟩⟩
      cases t₁ with | mk a₁ b₁ => cases t₂ with | mk a₂ b₂ =>
      cases a₁; cases b₁; cases a₂; cases b₂
      dsimp only at hb1 hb2 hp1 hp2
      rw [hb1] at hp1; rw [hb2] at hp2
      split_ifs at hp1 <;> split_ifs at hp2 <;>
      · simp only [Prod.mk.injEq] at hp1 hp2
        rcases hp1 with ⟨rfl, rfl⟩; rcases hp2 with ⟨rfl, rfl⟩; rfl
    · intro ⟨⟨bx, by_⟩, ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩⟩ hmem
      rw [Finset.mem_product] at hmem
      have hr := hmem.2
      rw [Finset.mem_filter] at hr
      rcases hr.2 with ⟨hx, hy, h1, h2, h3⟩
      refine ⟨(orient bx (x₁, x₂), orient by_ (y₁, y₂)), ?_, ?_⟩
      · dsimp only [monoAll, nondeg]
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        simp only [neqPairs, Finset.mem_filter, Finset.mem_univ, true_and, orient, isMono4]
        cases bx <;> cases by_ <;>
        simp_all [ne_of_lt, ne_of_gt]
      · simp only [orient]
        cases bx <;> cases by_ <;>
        simp [hx, hy, not_lt_of_gt hx, not_lt_of_gt hy]
  have hle_nat : monoAll.card ≤ 4 * rectCount f + (n ^ 4 - (n * (n - 1)) ^ 2) := by omega
  have hsub_le : (n * (n - 1)) ^ 2 ≤ n ^ 4 := by
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    calc (n * (n - 1)) ^ 2 ≤ (n * n) ^ 2 := Nat.pow_le_pow_left this 2
      _ = n ^ 4 := by ring
  have hcast : ((4 * rectCount f + (n ^ 4 - (n * (n - 1)) ^ 2) : ℕ) : ℤ) =
      4 * (rectCount f : ℤ) + ((n : ℤ) ^ 4 - (n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) ^ 2) := by
    push_cast [Nat.cast_sub hsub_le]; ring
  rw [← hcast]
  exact_mod_cast hle_nat

/-- Finite-`n` 2D lower bound: for every `n ≥ 1`,
`n⁴ ≤ 8 * (4 * ρ(n, n) + (n⁴ - n² (n - 1)²))`. -/
theorem rho_finite_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ^ 4 ≤ 8 * (4 * (rho n n : ℤ) +
      ((n : ℤ) ^ 4 - (n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) ^ 2)) := by
  rcases exists_coloring2D_rectCount_eq_rho n n with ⟨f, hf⟩
  have h1 := homRect2D_sum_ge hn f
  have h2 := homRect2D_sum_le f
  rw [hf] at h2
  linarith

/-- Exact count of 2D colorings making a fixed rectangle monochromatic: `2 * 2^(a*b - 4)`. -/
private lemma card_colorings_mono_rect {a b : ℕ}
    (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) (hx : x₁ < x₂) (hy : y₁ < y₂) :
    8 * (Finset.univ.filter (fun f : Coloring2D a b =>
      IsMonoRect f x₁ x₂ y₁ y₂)).card =
    Fintype.card (Coloring2D a b) := by
  classical
  let V := Fin a × Fin b
  let corners : Finset V := {(x₁, y₁), (x₁, y₂), (x₂, y₁), (x₂, y₂)}
  have hcard_c : corners.card = 4 := by
    have heq : corners = ({x₁, x₂} : Finset (Fin a)) ×ˢ ({y₁, y₂} : Finset (Fin b)) := by
      ext ⟨x, y⟩
      simp only [corners, Finset.mem_insert, Finset.mem_singleton]
      rw [Finset.mem_product]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      change ((x, y) = (x₁, y₁) ∨ (x, y) = (x₁, y₂) ∨ (x, y) = (x₂, y₁) ∨ (x, y) = (x₂, y₂)) ↔ _
      simp only [Prod.mk.injEq]; tauto
    rw [heq, Finset.card_product, Finset.card_pair (ne_of_lt hx), Finset.card_pair (ne_of_lt hy)]
  let e1 : Coloring2D a b ≃ (V → Bool) :=
    { toFun := fun f v => f v.1 v.2
      invFun := fun g x y => g (x, y)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : (V → Bool) ≃ ((v : corners) → Bool) × ((v : (cornersᶜ : Finset V)) → Bool) :=
    { toFun := fun g => (fun v => g v.1, fun v => g v.1)
      invFun := fun p v => if h : v ∈ corners then p.1 ⟨v, h⟩ else p.2 ⟨v, Finset.mem_compl.mpr h⟩
      left_inv := fun g => by ext v; by_cases h : v ∈ corners <;> simp [h]
      right_inv := fun ⟨p1, p2⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · have hn : v ∉ corners := Finset.mem_compl.mp hv; simp [hn] }
  let e := e1.trans e2
  have hmono_iff : ∀ f : Coloring2D a b,
      IsMonoRect f x₁ x₂ y₁ y₂ ↔ ∃ col : Bool, (e f).1 = fun _ => col := by
    intro f; constructor
    · intro hr
      refine ⟨f x₁ y₁, ?_⟩
      ext ⟨v, hv⟩
      rcases hr with ⟨_, _, h1, h2, h3⟩
      simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [e, e1, e2, h1, h2, h3]
    · rintro ⟨col, hcol⟩
      have hval : ∀ v (hv : v ∈ corners), f v.1 v.2 = col := by
        intro v hv; simpa [e, e1, e2] using congrFun hcol ⟨v, hv⟩
      have h00 := hval (x₁, y₁) (by simp [corners])
      refine ⟨hx, hy, ?_, ?_, ?_⟩
      · rw [hval (x₁, y₂) (by simp [corners]), h00]
      · rw [hval (x₂, y₁) (by simp [corners]), h00]
      · rw [hval (x₂, y₂) (by simp [corners]), h00]
  have hcard_mono : (Finset.univ.filter (fun f : Coloring2D a b =>
      IsMonoRect f x₁ x₂ y₁ y₂)).card =
      2 * Fintype.card ((v : (cornersᶜ : Finset V)) → Bool) := by
    let target : Finset (Bool × ((v : (cornersᶜ : Finset V)) → Bool)) := Finset.univ
    have htc : target.card = 2 * Fintype.card ((v : (cornersᶜ : Finset V)) → Bool) := by
      simp [target, Fintype.card_prod, Fintype.card_bool]
    rw [← htc]
    refine Finset.card_bij (fun f _ => (f x₁ y₁, (e f).2)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      rcases (hmono_iff f₁).mp hf₁ with ⟨c₁, hc₁⟩
      rcases (hmono_iff f₂).mp hf₂ with ⟨c₂, hc₂⟩
      simp only [Prod.mk.injEq] at heq
      have h1 : f₁ x₁ y₁ = c₁ := by simpa [e, e1, e2] using congrFun hc₁ ⟨(x₁, y₁), by simp [corners]⟩
      have h2 : f₂ x₁ y₁ = c₂ := by simpa [e, e1, e2] using congrFun hc₂ ⟨(x₁, y₁), by simp [corners]⟩
      have hc : c₁ = c₂ := by rw [← h1, ← h2, heq.1]
      apply e.injective
      exact Prod.ext (by rw [hc₁, hc₂, hc]) heq.2
    · intro ⟨col, rest⟩ _
      refine ⟨e.symm (fun _ => col, rest), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmono_iff]; exact ⟨col, by simp⟩
      · refine Prod.ext ?_ (by simp)
        have hmem : (x₁, y₁) ∈ corners := by simp [corners]
        change (e.symm (fun _ => col, rest)) x₁ y₁ = col
        simp [e, e1, e2, hmem]
  have hcard_tot : Fintype.card (Coloring2D a b) =
      16 * Fintype.card ((v : (cornersᶜ : Finset V)) → Bool) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, hcard_c]
    norm_num
  rw [hcard_mono, hcard_tot]; ring

/-- Alm & Miller Lemma 7.1 (exact form): `8 * ρ(a, b) ≤ C(a, 2) * C(b, 2)`. -/
theorem rho_upper_bound (a b : ℕ) : 8 * rho a b ≤ a.choose 2 * b.choose 2 := by
  classical
  have hsum : 8 * ∑ f : Coloring2D a b, rectCount f =
      Fintype.card (Coloring2D a b) * (a.choose 2 * b.choose 2) := by
    simp_rw [rectCount, Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ q ∈ orderedPairs a ×ˢ orderedPairs b,
        8 * (∑ f : Coloring2D a b, if IsMonoRect f q.1.1 q.1.2 q.2.1 q.2.2 then 1 else 0) =
        Fintype.card (Coloring2D a b) := by
      intro q hq
      rw [Finset.mem_product] at hq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [← Finset.card_filter]
      exact card_colorings_mono_rect q.1.1 q.1.2 q.2.1 q.2.2 hq.1 hq.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
        card_orderedPairs, card_orderedPairs, smul_eq_mul]
    ring
  have hle : Fintype.card (Coloring2D a b) * (8 * rho a b) ≤
      8 * ∑ f : Coloring2D a b, rectCount f := by
    rw [Finset.mul_sum]
    calc Fintype.card (Coloring2D a b) * (8 * rho a b)
        = ∑ _f : Coloring2D a b, 8 * rho a b := by simp
      _ ≤ ∑ f : Coloring2D a b, 8 * rectCount f :=
          Finset.sum_le_sum (fun f _ => Nat.mul_le_mul_left 8 (rho_le f))
  rw [hsum] at hle
  exact Nat.le_of_mul_le_mul_left hle Fintype.card_pos

/-- **2D Asymptotic Limit (Problem 4)**: `lim_{n → ∞} ρ(n, n) / C(n, 2)² = 1 / 8`. -/
theorem tendsto_rho_density :
    Filter.Tendsto (fun n : ℕ => (rho n n : ℝ) / ((n.choose 2 : ℝ) ^ 2))
      Filter.atTop (nhds ((1 : ℝ) / 8)) := by
  have hub : ∀ᶠ n : ℕ in Filter.atTop,
      (rho n n : ℝ) / ((n.choose 2 : ℝ) ^ 2) ≤ (1 : ℝ) / 8 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hpos : (0 : ℝ) < (n.choose 2 : ℝ) ^ 2 := by
      have : 0 < n.choose 2 := Nat.choose_pos hn; positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
    have hnat : (8 * rho n n : ℝ) ≤ (n.choose 2 : ℝ) ^ 2 := by
      have h := rho_upper_bound n n
      rw [← sq] at h
      exact_mod_cast h
    linarith
  have hlb : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / 8 - 4 / ((n : ℝ) - 1) ≤ (rho n n : ℝ) / ((n.choose 2 : ℝ) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rcases exists_coloring2D_rectCount_eq_rho n n with ⟨f, hf⟩
    have h1 := homRect2D_sum_ge (by omega : 1 ≤ n) f
    have h2 := homRect2D_sum_le f
    rw [hf] at h2
    have hfin : (n : ℤ) ^ 4 ≤
        8 * (4 * (rho n n : ℤ) + ((n : ℤ) ^ 4 - (n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) ^ 2)) := by
      linarith
    have hfinR : (n : ℝ) ^ 4 ≤
        8 * (4 * (rho n n : ℝ) + ((n : ℝ) ^ 4 - (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)) := by
      have hm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hm1] at hfin; exact_mod_cast hfin
    have hch : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h2' := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      rw [← Nat.choose_two_right] at h2'
      have h2r : (2 * n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2'
      have hm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [Nat.cast_mul, hm1] at h2r; exact_mod_cast h2r
    have hdenom : 4 * (n.choose 2 : ℝ) ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
      have : (2 * (n.choose 2 : ℝ)) ^ 2 = ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by rw [hch]
      linarith [show (2 * (n.choose 2 : ℝ)) ^ 2 = 4 * (n.choose 2 : ℝ) ^ 2 by ring,
                show ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 by ring]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) ^ 2 := by
      have : 0 < n.choose 2 := Nat.choose_pos hn; positivity
    have hmul_goal : ((1 : ℝ) / 8 - 4 / ((n : ℝ) - 1)) * (n.choose 2 : ℝ) ^ 2 ≤ (rho n n : ℝ) := by
      have hstep1 : (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr; linarith
        nlinarith [sq_nonneg (n : ℝ)]
      have hpoly : (n : ℝ) ^ 2 - ((n : ℝ) - 1) ^ 2 ≤ 4 * ((n : ℝ) - 1) := by linarith
      have hpoly2 : (n : ℝ) ^ 4 - (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 ≤
          4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
        have : (n : ℝ) ^ 4 - (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 =
            (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - ((n : ℝ) - 1) ^ 2) := by ring
        rw [this]; nlinarith [sq_nonneg (n : ℝ)]
      have hstep3 : (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 - 8 * 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ≤
          32 * (rho n n : ℝ) := by linarith
      have hrew : ((1 : ℝ) / 8 - 4 / ((n : ℝ) - 1)) * (n.choose 2 : ℝ) ^ 2 =
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 - 8 * 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) / 32 := by
        have h1' : (n.choose 2 : ℝ) ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 / 4 := by linarith
        rw [h1']; field_simp [ne_of_gt hn1_pos]; ring
      rw [hrew]; linarith
    exact (le_div_iff₀ hch_pos).mpr hmul_goal
  have hlow_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / 8 - 4 / ((n : ℝ) - 1))
      Filter.atTop (nhds ((1 : ℝ) / 8)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (4 : ℝ) / ((n : ℝ) - 1)) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 1) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hsub
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlb hub

end BoxFree
