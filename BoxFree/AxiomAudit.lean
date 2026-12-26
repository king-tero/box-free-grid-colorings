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
2. Exact `@` type-signature guards on all main theorems.
3. `#guard_msgs in #print axioms` guards covering every advertised theorem, infinite
   family, Table 1–4 entry, and raw certificate witness in the paper.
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
example : ∀ (a b : ℕ), 0 < rho a b →
    NGrid a b ≤ ((2 * a.choose 2 * b.choose 2 / rho a b : ℕ) : ENat) := @NGrid_le_layer_bound
example : ∀ (a b : ℕ), rho a b = 0 → NGrid a b = ⊤ := @NGrid_eq_top_of_rho_eq_zero
example : Filter.Tendsto (fun n : ℕ => (mCube n : ℝ) / ((n.choose 2 : ℝ) ^ 3))
    Filter.atTop (nhds (1 / 128 : ℝ)) := @tendsto_mCube_density
example : Filter.Tendsto (fun n : ℕ => (rho n n : ℝ) / ((n.choose 2 : ℝ) ^ 2))
    Filter.atTop (nhds (1 / 8 : ℝ)) := @tendsto_rho_density
example : ∀ (m : ℕ), 2 * m ^ 2 * (m - 1) * (4 * m + 1) + 2 * m ^ 2 ≤ rho (4 * m + 1) (4 * m + 1) :=
    @rho_4m_add_1_ge
example : 1050 ≤ mCube 21 := @mCube_21_ge_1050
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

/-! ### 3. Exhaustive Compile-Time Axiom Audits -/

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

-- Section 5: Complete 12×12 exact `ρ(a, b)` table (all 34 new entries + diagonal values)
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
