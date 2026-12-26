import BoxFree.Basic
import BoxFree.Cube16
import BoxFree.Asymptotics
import BoxFree.ParityBound
import BoxFree.HadamardRho
import BoxFree.Table3
import BoxFree.Grid5x7
import BoxFree.ExactRhoTable

/-!
# Compile-Time Kernel Audit: Definitions, Signatures, and Standard Axioms

Every check below is enforced by Lean 4 during `lake build BoxFree --wfail`
(and replayed from scratch by `lake env leanchecker --fresh BoxFree.AxiomAudit`):
1. Definitional unfolding checks (`rfl`) on every core predicate and extremal parameter.
2. Exact `@` type-signature guards on all main theorems (including the general parity
   bound, conference-graph theorem, and both universal prime-power families).
3. One-to-one claim-mapping conjunction theorems covering every clause of all 11
   structured claims in `claim_mappings.json`.
4. `#guard_msgs in #print axioms` guards covering every advertised theorem, infinite
   family, Table 1–4 entry, claim-mapping bundle, and raw certificate witness in the paper.
-/

namespace BoxFree

/-! ### 1. Definitional Unfolding Checks (`rfl`) -/

example {a b : ℕ} (f : Coloring2D a b) (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) :
    IsMonoRect f x₁ x₂ y₁ y₂ =
      (x₁ < x₂ ∧ y₁ < y₂ ∧
       f x₁ y₂ = f x₁ y₁ ∧ f x₂ y₁ = f x₁ y₁ ∧ f x₂ y₂ = f x₁ y₁) := rfl

example {a b c : ℕ} (f : Coloring3D a b c)
    (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) (z₁ z₂ : Fin c) :
    IsMonoBox f x₁ x₂ y₁ y₂ z₁ z₂ =
      (x₁ < x₂ ∧ y₁ < y₂ ∧ z₁ < z₂ ∧
       f x₁ y₁ z₂ = f x₁ y₁ z₁ ∧ f x₁ y₂ z₁ = f x₁ y₁ z₁ ∧
       f x₁ y₂ z₂ = f x₁ y₁ z₁ ∧ f x₂ y₁ z₁ = f x₁ y₁ z₁ ∧
       f x₂ y₁ z₂ = f x₁ y₁ z₁ ∧ f x₂ y₂ z₁ = f x₁ y₁ z₁ ∧
       f x₂ y₂ z₂ = f x₁ y₁ z₁) := rfl

example {a b c : ℕ} (f : Coloring3D a b c) :
    IsBoxFree f = (∀ x₁ x₂ y₁ y₂ z₁ z₂, ¬ IsMonoBox f x₁ x₂ y₁ y₂ z₁ z₂) := rfl

example (a b : ℕ) :
    rho a b = sInf (Set.range (rectCount (a := a) (b := b))) := rfl

example (n : ℕ) :
    mCube n = sInf (Set.range (boxCount (a := n) (b := n) (c := n))) := rfl

example (a b : ℕ) :
    NGrid a b = ⨆ (c : ℕ) (_ : ∃ f : Coloring3D a b c, IsBoxFree f), (c : ENat) := rfl

/-! ### 2. Exact Type-Signature Guards (`@`) -/

example : ∀ (n : ℕ), n ≤ 16 → mCube n = 0 := @mCube_eq_zero_of_le_16
example : IsBoxFree paley11Coloring := @paley11_isBoxFree
example : ∀ (a b : ℕ), 0 < rho a b →
    NGrid a b ≤ ((2 * a.choose 2 * b.choose 2 / rho a b : ℕ) : ENat) := @NGrid_le_layer_bound
example : ∀ (a b : ℕ), rho a b = 0 → NGrid a b = ⊤ := @NGrid_eq_top_of_rho_eq_zero
example : Filter.Tendsto (fun n : ℕ => (mCube n : ℝ) / ((n.choose 2 : ℝ) ^ 3))
    Filter.atTop (nhds (1 / 128 : ℝ)) := @tendsto_mCube_density
example : Filter.Tendsto (fun n : ℕ => (rho n n : ℝ) / ((n.choose 2 : ℝ) ^ 2))
    Filter.atTop (nhds (1 / 8 : ℝ)) := @tendsto_rho_density
example : ∀ {a b : ℕ}, a % 2 = 1 → ∀ (m : ℕ), 1 ≤ m → ∀ (f : Coloring2D a b),
    2 * (m : ℤ) * ((m : ℤ) - 1) * (b.choose 2 : ℤ) +
    (2 * (m : ℤ) - 1) * ((a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) -
                          2 * (m : ℤ) * (b.choose 2 : ℤ)) +
    (((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) ≤ 2 * (rectCount f : ℤ) :=
    @parity_sharpened_bound_int
example : ∀ (m : ℕ), 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 ≤ rho (4 * m + 1) (4 * m + 1) :=
    @rho_4m_add_1_ge
example : 1050 ≤ mCube 21 := @mCube_21_ge_1050
example : ∀ (m : ℕ), 1 ≤ m → (4 * m - 1).choose 2 * (m - 1) ^ 2 ≤ rho (4 * m - 1) (4 * m - 1) :=
    @rho_4m_sub_1_ge
example : ∀ (m : ℕ), 1 ≤ m → ∀ (f : Coloring2D (4 * m - 1) (4 * m - 1)),
    (∀ j₁ j₂ : Fin (4 * m - 1), j₁ < j₂ → kCol f true j₁ j₂ = m - 1 ∧ kCol f false j₁ j₂ = m) →
    rho (4 * m - 1) (4 * m - 1) = (4 * m - 1).choose 2 * (m - 1) ^ 2 :=
    @rho_4m_sub_1_eq_of_design
example : ∀ (p k m : ℕ) [Fact (Nat.Prime p)], k ≠ 0 → 1 ≤ m → p ^ k = 4 * m - 1 →
    rho (4 * m - 1) (4 * m - 1) = (4 * m - 1).choose 2 * (m - 1) ^ 2 :=
    @rho_prime_pow_4m_sub_1
example : ∀ (m : ℕ), 1 ≤ m → ∀ (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m) →
    (∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1) →
    (∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m) →
    ∀ (D : Fin (4 * m + 1) → Bool),
    ((Finset.univ.filter (fun u => D u = true)).card = 2 * m ∨
     (Finset.univ.filter (fun u => D u = true)).card = 2 * m + 1) →
    rectCount (fun i j : Fin (4 * m + 1) => if i = j then D i else adj i j) =
      2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 :=
    @rectCount_conferenceMatrix_any
example : ∀ (m : ℕ), 1 ≤ m → ∀ (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m) →
    (∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1) →
    (∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m) →
    ∀ (D : Fin (4 * m + 1) → Bool),
    ((Finset.univ.filter (fun u => D u = true)).card = 2 * m ∨
     (Finset.univ.filter (fun u => D u = true)).card = 2 * m + 1) →
    rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 :=
    @rho_4m_add_1_eq_of_srg_any
example : ∀ (p k m : ℕ) [Fact (Nat.Prime p)], k ≠ 0 → 1 ≤ m → p ^ k = 4 * m + 1 →
    rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 :=
    @rho_prime_pow_4m_add_1
example : NGrid 7 7 = 42 := @NGrid_7_7_eq_42
example : NGrid 3 8 = 84 := @NGrid_3_8_eq_84
example : NGrid 4 8 = 84 := @NGrid_4_8_eq_84
example : ∀ {a b : ℕ}, a ≤ 16 → b ≤ 16 → (18 : ENat) ≤ NGrid a b := @NGrid_ge_18_of_le_16
example : mCube 17 ≤ 220 := @mCube_17_le_220
example : ∀ (x y z : Fin 16),
    coloringOfMasks (c := 18) grid16x16x18Masks x y ⟨z.1, by omega⟩ = cube16Coloring x y z :=
    @grid16x16x18_extends_cube16
example : ∀ (x y z : Fin 16),
    coloringOfMasks (c := 17) grid17x17x17Masks ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ ⟨z.1, by omega⟩ =
      cube16Coloring x y z := @grid17x17x17_extends_cube16

/-! ### 3. One-to-One Claim-Mapping Conjunction Theorems -/

/-- Full conjunction for Theorem 2.1 (`cube16_box_free`). -/
theorem cube16_thm_full :
    IsBoxFree cube16Coloring ∧ (∀ n : ℕ, n ≤ 16 → mCube n = 0) ∧ 0 < mCube 21 :=
  ⟨cube16_isBoxFree, mCube_eq_zero_of_le_16, by have := mCube_21_ge_1050; omega⟩

/-- Full conjunction for Theorem 3.1 (`limit_3d`). -/
theorem lim3d_full :
    (∀ n : ℕ, 1 ≤ n →
      (n : ℤ) ^ 6 ≤ 128 * (8 * (mCube n : ℤ) +
        ((n : ℤ) ^ 6 - (n : ℤ) ^ 3 * ((n - 1 : ℕ) : ℤ) ^ 3))) ∧
    (∀ n : ℕ, 128 * mCube n ≤ (n.choose 2) ^ 3) ∧
    Filter.Tendsto (fun n : ℕ => (mCube n : ℝ) / ((n.choose 2 : ℝ) ^ 3))
      Filter.atTop (nhds ((1 : ℝ) / 128)) :=
  ⟨mCube_finite_lower_bound, mCube_upper_bound, tendsto_mCube_density⟩

/-- Full conjunction for Theorem 3.2 (`limit_2d`). -/
theorem lim2d_full :
    (∀ n : ℕ, 1 ≤ n →
      (n : ℤ) ^ 4 ≤ 8 * (4 * (rho n n : ℤ) +
        ((n : ℤ) ^ 4 - (n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) ^ 2))) ∧
    (∀ n : ℕ, 8 * rho n n ≤ (n.choose 2) ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => (rho n n : ℝ) / ((n.choose 2 : ℝ) ^ 2))
      Filter.atTop (nhds ((1 : ℝ) / 8)) :=
  ⟨rho_finite_lower_bound, fun n => by simpa [sq] using rho_upper_bound n n, tendsto_rho_density⟩

/-- Full conjunction for Theorem 4.1 (`parity_bound`): general odd-`a` bound and `n = 4m + 1` case. -/
theorem parity_bound_full :
    (∀ (a b m : ℕ), a % 2 = 1 → 1 ≤ m →
      2 * (m : ℤ) * ((m : ℤ) - 1) * (b.choose 2 : ℤ) +
      (2 * (m : ℤ) - 1) * ((a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) -
                            2 * (m : ℤ) * (b.choose 2 : ℤ)) +
      (((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) ≤ 2 * (rho a b : ℤ)) ∧
    (∀ (m : ℕ), 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 ≤ rho (4 * m + 1) (4 * m + 1)) :=
  ⟨fun a b m ha hm => by
     rcases exists_coloring2D_rectCount_eq_rho a b with ⟨f, hf⟩
     rw [← hf]; exact parity_sharpened_bound_int ha m hm f,
   rho_4m_add_1_ge⟩

/-- Full conjunction for Corollary 4.2 (`m21_and_parity_corollaries`). -/
theorem parity_corollaries_full :
    2 ≤ rho 5 5 ∧ 80 ≤ rho 9 9 ∧ NGrid 9 9 ≤ 32 ∧
    486 ≤ rho 13 13 ∧ 1664 ≤ rho 17 17 ∧
    4250 ≤ rho 21 21 ∧ 1050 ≤ mCube 21 ∧
    42 ≤ rho 7 9 ∧ NGrid 7 9 ≤ 36 :=
  ⟨rho_5_5_ge, rho_9_9_ge, NGrid_le_of_all_le (fun f hf => N_9_9_le_32 f hf),
   rho_13_13_ge, rho_17_17_ge, rho_21_21_ge, mCube_21_ge_1050,
   rho_7_9_ge, NGrid_le_of_all_le (fun f hf => N_7_9_le_36 f hf)⟩

/-- Full conjunction for Theorem 4.3 (`hadamard_family`). -/
theorem hadamard_family_full :
    (∀ (m : ℕ), 1 ≤ m → (4 * m - 1).choose 2 * (m - 1) ^ 2 ≤ rho (4 * m - 1) (4 * m - 1)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (f : Coloring2D (4 * m - 1) (4 * m - 1)),
      (∀ j₁ j₂ : Fin (4 * m - 1), j₁ < j₂ → kCol f true j₁ j₂ = m - 1 ∧ kCol f false j₁ j₂ = m) →
      rho (4 * m - 1) (4 * m - 1) = (4 * m - 1).choose 2 * (m - 1) ^ 2) ∧
    (∀ (p k m : ℕ) [Fact (Nat.Prime p)], k ≠ 0 → 1 ≤ m → p ^ k = 4 * m - 1 →
      rho (4 * m - 1) (4 * m - 1) = (4 * m - 1).choose 2 * (m - 1) ^ 2) :=
  ⟨rho_4m_sub_1_ge, rho_4m_sub_1_eq_of_design,
   fun p k m _ hk hm hq => rho_prime_pow_4m_sub_1 p k m hk hm hq⟩

/-- Full conjunction for Theorem 4.4 (`conference_family`). -/
theorem conference_family_full :
    (∀ (m : ℕ), 1 ≤ m → ∀ (adj : Fin (4 * m + 1) → Fin (4 * m + 1) → Bool),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      (∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * m) →
      (∀ u v, u ≠ v → adj u v = true →
        (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m - 1) →
      (∀ u v, u ≠ v → adj u v = false →
        (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = m) →
      ∀ (D : Fin (4 * m + 1) → Bool),
      ((Finset.univ.filter (fun u => D u = true)).card = 2 * m ∨
       (Finset.univ.filter (fun u => D u = true)).card = 2 * m + 1) →
      rectCount (fun i j : Fin (4 * m + 1) => if i = j then D i else adj i j) =
        2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 ∧
      rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2) ∧
    (∀ (p k m : ℕ) [Fact (Nat.Prime p)], k ≠ 0 → 1 ≤ m → p ^ k = 4 * m + 1 →
      rho (4 * m + 1) (4 * m + 1) = 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2) :=
  ⟨fun m hm adj hsym hirr hreg hlam hmu D hD =>
     ⟨rectCount_conferenceMatrix_any m hm adj hsym hirr hreg hlam hmu D hD,
      rho_4m_add_1_eq_of_srg_any m hm adj hsym hirr hreg hlam hmu D hD⟩,
   fun p k m _ hk hm hq => rho_prime_pow_4m_add_1 p k m hk hm hq⟩

/-- Full conjunction for Theorem 6.2 (`table3_bounds`). -/
theorem table3_all_bounds :
    NGrid 3 8 = 84 ∧ NGrid 4 8 = 84 ∧ NGrid 7 7 = 42 ∧
    ((48 : ENat) ≤ NGrid 6 7 ∧ NGrid 6 7 ≤ 52) ∧
    ((43 : ENat) ≤ NGrid 6 8 ∧ NGrid 6 8 ≤ 46) ∧
    ((43 : ENat) ≤ NGrid 5 8 ∧ NGrid 5 8 ≤ 46) ∧
    ((26 : ENat) ≤ NGrid 7 8 ∧ NGrid 7 8 ≤ 39) ∧
    ((21 : ENat) ≤ NGrid 8 8 ∧ NGrid 8 8 ≤ 39) ∧
    (∀ {a b : ℕ}, a ≤ 16 → b ≤ 16 →
      (∃ f : Coloring3D a b 18, IsBoxFree f) ∧ (18 : ENat) ≤ NGrid a b) :=
  ⟨NGrid_3_8_eq_84, NGrid_4_8_eq_84, NGrid_7_7_eq_42,
   ⟨le_NGrid_of_isBoxFree _ grid6x7x48_isBoxFree, NGrid_le_of_all_le (fun f hf => N_6_7_le_52 f hf)⟩,
   ⟨le_NGrid_of_isBoxFree _ grid6x8x43_isBoxFree, NGrid_le_of_all_le (fun f hf => N_6_8_le_46 f hf)⟩,
   ⟨let ⟨f, hf⟩ := grid5x8x43_isBoxFree; le_NGrid_of_isBoxFree f hf,
    NGrid_le_of_all_le (fun f hf => N_5_8_le_46 f hf)⟩,
   ⟨le_NGrid_of_isBoxFree _ grid7x8x26_isBoxFree, NGrid_le_of_all_le (fun f hf => N_7_8_le_39 f hf)⟩,
   ⟨le_NGrid_of_isBoxFree _ grid8x8x21_isBoxFree, NGrid_le_of_all_le (fun f hf => N_8_8_le_39 f hf)⟩,
   fun ha hb => ⟨exists_isBoxFree_of_le_16_18 ha hb, NGrid_ge_18_of_le_16 ha hb⟩⟩

/-- Full conjunction for Theorem 6.3 (`grid5x7_obstructions`). -/
theorem grid5x7_all_obstructions :
    (∀ (f : Coloring2D 5 7), rectCount f ≤ 9 → ∀ j : Fin 7, colWt f j = 2 ∨ colWt f j = 3) ∧
    (∀ (f : Coloring2D 5 7), rectCount f = 8 →
      let k := (Finset.univ.filter (fun j : Fin 7 => colWt f j = 3)).card
      2 ≤ k ∧ k ≤ 5 ∧ colorRectCount f true = 2 * k - 3 ∧
        colorRectCount f false = 11 - 2 * k ∧ colorRectCount f true % 2 = 1) ∧
    (∀ (f : Coloring2D 5 7), (∀ i₁ i₂ j, f i₁ j = f i₂ j) → 90 ≤ rectCount f) ∧
    (∀ (f : Coloring2D 5 7), (∀ i j₁ j₂, f i j₁ = f i j₂) → 84 ≤ rectCount f) ∧
    (∀ {c : ℕ}, 44 ≤ c → ∀ (f : Coloring3D 5 7 c), IsBoxFree f → ∀ z₀ : Fin c, rectCount (layer f z₀) < 84) ∧
    (∀ {c : ℕ}, 44 ≤ c → ∀ (f : Coloring3D 5 7 c), IsBoxFree f →
      ∀ (π : Equiv.Perm (Fin 5)), π ^ 5 = 1 → (∀ i₁ i₂, ∃ k : ℕ, (π ^ k) i₁ = i₂) →
      ∀ (τ : Equiv.Perm (Fin c)), (∀ i j z, f (π i) j (τ z) = f i j z) → 5 ∣ c ∧ c ≠ 51 ∧ c ≠ 52) ∧
    (∀ {c : ℕ}, 44 ≤ c → ∀ (f : Coloring3D 5 7 c), IsBoxFree f →
      ∀ (σ : Equiv.Perm (Fin 7)), σ ^ 7 = 1 → (∀ j₁ j₂, ∃ k : ℕ, (σ ^ k) j₁ = j₂) →
      ∀ (τ : Equiv.Perm (Fin c)), (∀ i j z, f i (σ j) (τ z) = f i j z) → 7 ∣ c ∧ c ≠ 51 ∧ c ≠ 52) :=
  ⟨grid5x7_colWt_two_or_three, grid5x7_minimal_color_split,
   grid5x7_const_cols_rectCount_ge, grid5x7_const_rows_rectCount_ge,
   fun hc f hf z₀ => grid5x7_no_heavy_layer hc f hf z₀,
   fun hc f hf π hπ5 hπt τ hinv => grid5x7_row_5cycle_dvd hc f hf π hπ5 hπt τ hinv,
   fun hc f hf σ hσ7 hσt τ hinv => grid5x7_col_7cycle_dvd hc f hf σ hσ7 hσt τ hinv⟩

/-! ### 4. Exhaustive Compile-Time Axiom Audits -/

-- One-to-one claim-mapping conjunction theorems (all 11 claims covered)
/-- info: 'BoxFree.cube16_thm_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube16_thm_full
/-- info: 'BoxFree.lim3d_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lim3d_full
/-- info: 'BoxFree.lim2d_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lim2d_full
/-- info: 'BoxFree.parity_bound_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parity_bound_full
/-- info: 'BoxFree.parity_corollaries_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parity_corollaries_full
/-- info: 'BoxFree.hadamard_family_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hadamard_family_full
/-- info: 'BoxFree.conference_family_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conference_family_full
/-- info: 'BoxFree.table3_all_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table3_all_bounds
/-- info: 'BoxFree.grid5x7_all_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_all_obstructions

-- Section 1: Core layer bounds and `N(a, b) ∈ ℕ ∪ {∞}`
/-- info: 'BoxFree.layer_bound_of_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layer_bound_of_isBoxFree
/-- info: 'BoxFree.layer_box_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layer_box_bound
/-- info: 'BoxFree.le_NGrid_of_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms le_NGrid_of_isBoxFree
/-- info: 'BoxFree.NGrid_le_of_all_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_le_of_all_le
/-- info: 'BoxFree.NGrid_le_layer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_le_layer_bound
/-- info: 'BoxFree.NGrid_eq_top_of_rho_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_eq_top_of_rho_eq_zero

-- Section 2: Box-free `[16]³`, Paley `[11]³`, `[16]×[16]×[18]`, and `m(17) ≤ 220`
/-- info: 'BoxFree.cube16_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube16_isBoxFree
/-- info: 'BoxFree.mCube_eq_zero_of_le_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mCube_eq_zero_of_le_16
/-- info: 'BoxFree.exists_isBoxFree_of_le_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_isBoxFree_of_le_16
/-- info: 'BoxFree.cube16_ones_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube16_ones_eq
/-- info: 'BoxFree.cube16_layer_rectCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube16_layer_rectCount
/-- info: 'BoxFree.paley11_isBoxFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms paley11_isBoxFree
/-- info: 'BoxFree.grid16x16x18_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid16x16x18_isBoxFree
/-- info: 'BoxFree.grid16x16x18_extends_cube16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms grid16x16x18_extends_cube16
/-- info: 'BoxFree.exists_isBoxFree_of_le_16_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_isBoxFree_of_le_16_18
/-- info: 'BoxFree.NGrid_ge_18_of_le_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_ge_18_of_le_16
/-- info: 'BoxFree.grid17x17x17_boxCount_eq_220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid17x17x17_boxCount_eq_220
/-- info: 'BoxFree.grid17x17x17_extends_cube16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms grid17x17x17_extends_cube16
/-- info: 'BoxFree.mCube_17_le_220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mCube_17_le_220

-- Section 3: Exact 3D and 2D asymptotics
/-- info: 'BoxFree.mCube_finite_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mCube_finite_lower_bound
/-- info: 'BoxFree.mCube_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mCube_upper_bound
/-- info: 'BoxFree.tendsto_mCube_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tendsto_mCube_density
/-- info: 'BoxFree.rho_finite_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_finite_lower_bound
/-- info: 'BoxFree.rho_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_upper_bound
/-- info: 'BoxFree.tendsto_rho_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tendsto_rho_density

-- Section 4: Parity-sharpened bound and infinite exact prime-power families
/-- info: 'BoxFree.parity_sharpened_bound_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parity_sharpened_bound_int
/-- info: 'BoxFree.rho_4m_add_1_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4m_add_1_ge
/-- info: 'BoxFree.mCube_21_ge_1050' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mCube_21_ge_1050
/-- info: 'BoxFree.rho_4m_sub_1_eq_of_design' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4m_sub_1_eq_of_design
/-- info: 'BoxFree.rho_prime_pow_4m_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_prime_pow_4m_sub_1
/-- info: 'BoxFree.rectCount_conferenceMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rectCount_conferenceMatrix
/-- info: 'BoxFree.rectCount_conferenceMatrix_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rectCount_conferenceMatrix_add_one
/-- info: 'BoxFree.rectCount_conferenceMatrix_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rectCount_conferenceMatrix_any
/-- info: 'BoxFree.rho_4m_add_1_eq_of_srg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4m_add_1_eq_of_srg
/-- info: 'BoxFree.rho_4m_add_1_eq_of_srg_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4m_add_1_eq_of_srg_any
/-- info: 'BoxFree.rho_prime_pow_4m_add_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_prime_pow_4m_add_1

-- Section 5: Complete 12×12 exact `ρ(a, b)` table (all 34 entries beyond `[AM2026, Table 2]` + diagonal values)
/-- info: 'BoxFree.rho_3_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_3_9_eq
/-- info: 'BoxFree.rho_3_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_3_10_eq
/-- info: 'BoxFree.rho_3_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_3_11_eq
/-- info: 'BoxFree.rho_3_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_3_12_eq
/-- info: 'BoxFree.rho_4_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4_9_eq
/-- info: 'BoxFree.rho_4_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4_10_eq
/-- info: 'BoxFree.rho_4_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4_11_eq
/-- info: 'BoxFree.rho_4_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4_12_eq
/-- info: 'BoxFree.rho_5_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_5_9_eq
/-- info: 'BoxFree.rho_5_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_5_10_eq
/-- info: 'BoxFree.rho_5_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_5_11_eq
/-- info: 'BoxFree.rho_5_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_5_12_eq
/-- info: 'BoxFree.rho_6_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_6_9_eq
/-- info: 'BoxFree.rho_6_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_6_10_eq
/-- info: 'BoxFree.rho_6_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_6_11_eq
/-- info: 'BoxFree.rho_6_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_6_12_eq
/-- info: 'BoxFree.rho_7_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_7_9_eq
/-- info: 'BoxFree.rho_7_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_7_10_eq
/-- info: 'BoxFree.rho_7_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_7_11_eq
/-- info: 'BoxFree.rho_7_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_7_12_eq
/-- info: 'BoxFree.rho_8_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_8_9_eq
/-- info: 'BoxFree.rho_8_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_8_10_eq
/-- info: 'BoxFree.rho_8_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_8_11_eq
/-- info: 'BoxFree.rho_8_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_8_12_eq
/-- info: 'BoxFree.rho_9_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_9_9_eq
/-- info: 'BoxFree.rho_9_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_9_10_eq
/-- info: 'BoxFree.rho_9_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_9_11_eq
/-- info: 'BoxFree.rho_9_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_9_12_eq
/-- info: 'BoxFree.rho_10_10_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_10_10_eq
/-- info: 'BoxFree.rho_10_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_10_11_eq
/-- info: 'BoxFree.rho_10_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_10_12_eq
/-- info: 'BoxFree.rho_11_11_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_11_11_eq
/-- info: 'BoxFree.rho_11_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_11_12_eq
/-- info: 'BoxFree.rho_12_12_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_12_12_eq

-- Diagonal values beyond 12×12 and Table 3 (`n = 16..21`) + raw file witnesses
/-- info: 'BoxFree.rho_5_5_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_5_5_eq
/-- info: 'BoxFree.rho_7_7_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_7_7_eq
/-- info: 'BoxFree.rho_13_13_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_13_13_eq
/-- info: 'BoxFree.rho_14_14_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_14_14_eq
/-- info: 'BoxFree.rho_15_15_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_15_15_eq
/-- info: 'BoxFree.rho_17_17_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_17_17_eq
/-- info: 'BoxFree.rho_19_19_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_19_19_eq
/-- info: 'BoxFree.rho_23_23_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_23_23_eq
/-- info: 'BoxFree.rho_25_25_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_25_25_eq
/-- info: 'BoxFree.rho_27_27_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_27_27_eq
/-- info: 'BoxFree.rho_29_29_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_29_29_eq
/-- info: 'BoxFree.rho_31_31_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_31_31_eq
/-- info: 'BoxFree.rho_9_9_witness_rectCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_9_9_witness_rectCount
/-- info: 'BoxFree.rho_13_13_witness_rectCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_13_13_witness_rectCount
/-- info: 'BoxFree.rho_17_17_witness_rectCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_17_17_witness_rectCount
/-- info: 'BoxFree.rho_16_16_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_16_16_ge
/-- info: 'BoxFree.rho_16_16_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_16_16_le
/-- info: 'BoxFree.rho_18_18_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_18_18_ge
/-- info: 'BoxFree.rho_18_18_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_18_18_le
/-- info: 'BoxFree.rho_20_20_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_20_20_ge
/-- info: 'BoxFree.rho_20_20_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_20_20_le
/-- info: 'BoxFree.rho_21_21_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_21_21_ge
/-- info: 'BoxFree.rho_21_21_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_21_21_le

-- All 18 improved Table 2 layer upper bounds (`7 ≤ a ≤ b ≤ 12`, `b ≥ 9`)
/-- info: 'BoxFree.N_7_9_le_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_9_le_36
/-- info: 'BoxFree.N_7_10_le_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_10_le_35
/-- info: 'BoxFree.N_7_11_le_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_11_le_32
/-- info: 'BoxFree.N_7_12_le_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_12_le_30
/-- info: 'BoxFree.N_8_9_le_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_8_9_le_36
/-- info: 'BoxFree.N_8_10_le_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_8_10_le_35
/-- info: 'BoxFree.N_8_11_le_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_8_11_le_32
/-- info: 'BoxFree.N_8_12_le_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_8_12_le_30
/-- info: 'BoxFree.N_9_9_le_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_9_9_le_32
/-- info: 'BoxFree.N_9_10_le_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_9_10_le_31
/-- info: 'BoxFree.N_9_11_le_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_9_11_le_29
/-- info: 'BoxFree.N_9_12_le_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_9_12_le_28
/-- info: 'BoxFree.N_10_10_le_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_10_10_le_31
/-- info: 'BoxFree.N_10_11_le_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_10_11_le_29
/-- info: 'BoxFree.N_10_12_le_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_10_12_le_28
/-- info: 'BoxFree.N_11_11_le_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_11_11_le_27
/-- info: 'BoxFree.N_11_12_le_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_11_12_le_26
/-- info: 'BoxFree.N_12_12_le_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_12_12_le_26

-- Section 6: Exact `N(a, b)` values, lower bounds, and `5 × 7` structural obstructions
/-- info: 'BoxFree.fano42_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fano42_isBoxFree
/-- info: 'BoxFree.N_7_7_le_42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_7_le_42
/-- info: 'BoxFree.NGrid_7_7_eq_42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_7_7_eq_42
/-- info: 'BoxFree.grid3x8x84_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid3x8x84_isBoxFree
/-- info: 'BoxFree.N_3_8_le_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_3_8_le_84
/-- info: 'BoxFree.NGrid_3_8_eq_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_3_8_eq_84
/-- info: 'BoxFree.grid4x8x84_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid4x8x84_isBoxFree
/-- info: 'BoxFree.N_4_8_le_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_4_8_le_84
/-- info: 'BoxFree.NGrid_4_8_eq_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_4_8_eq_84
/-- info: 'BoxFree.N_5_8_le_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_5_8_le_46
/-- info: 'BoxFree.N_6_7_le_52' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_6_7_le_52
/-- info: 'BoxFree.N_6_8_le_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_6_8_le_46
/-- info: 'BoxFree.N_7_8_le_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_8_le_39
/-- info: 'BoxFree.N_8_8_le_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_8_8_le_39
/-- info: 'BoxFree.grid6x7x48_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid6x7x48_isBoxFree
/-- info: 'BoxFree.grid6x8x43_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid6x8x43_isBoxFree
/-- info: 'BoxFree.grid5x8x43_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x8x43_isBoxFree
/-- info: 'BoxFree.grid7x8x26_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid7x8x26_isBoxFree
/-- info: 'BoxFree.grid8x8x21_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid8x8x21_isBoxFree
/-- info: 'BoxFree.colorRectCount_eq_card_monoRect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms colorRectCount_eq_card_monoRect
/-- info: 'BoxFree.rho_5_7_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_5_7_eq
/-- info: 'BoxFree.N_5_7_le_52' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_5_7_le_52
/-- info: 'BoxFree.NGrid_5_7_le_52' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NGrid_5_7_le_52
/-- info: 'BoxFree.grid5x7_colWt_two_or_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_colWt_two_or_three
/-- info: 'BoxFree.grid5x7_minimal_color_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_minimal_color_split
/-- info: 'BoxFree.grid5x7_const_cols_rectCount_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_const_cols_rectCount_ge
/-- info: 'BoxFree.grid5x7_const_rows_rectCount_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_const_rows_rectCount_ge
/-- info: 'BoxFree.grid5x7_no_heavy_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_no_heavy_layer
/-- info: 'BoxFree.grid5x7_row_5cycle_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_row_5cycle_dvd
/-- info: 'BoxFree.grid5x7_col_7cycle_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid5x7_col_7cycle_dvd

end BoxFree
