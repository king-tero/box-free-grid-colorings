import BoxFree.Basic
import BoxFree.Cube16
import BoxFree.Asymptotics
import BoxFree.ParityBound
import BoxFree.HadamardRho
import BoxFree.Table3
import BoxFree.Grid5x7
import BoxFree.ExactRhoTable

/-!
# Compile-Time Kernel Audit of Standard Axioms

Every `#guard_msgs in #print axioms` command below is checked directly by Lean 4
during `lake build BoxFree --wfail`. Any dependence on non-standard declarations
or compiler-trust extensions will fail the build immediately.
-/

namespace BoxFree

/-- info: 'BoxFree.layer_bound_of_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layer_bound_of_isBoxFree

/-- info: 'BoxFree.layer_box_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layer_box_bound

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

/-- info: 'BoxFree.parity_sharpened_bound_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parity_sharpened_bound_int

/-- info: 'BoxFree.rho_4m_add_1_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4m_add_1_ge

/-- info: 'BoxFree.mCube_21_ge_1050' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mCube_21_ge_1050

/-- info: 'BoxFree.N_9_9_le_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_9_9_le_32

/-- info: 'BoxFree.N_7_9_le_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_9_le_36

/-- info: 'BoxFree.N_12_12_le_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_12_12_le_26

/-- info: 'BoxFree.rho_16_16_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_16_16_ge

/-- info: 'BoxFree.rho_18_18_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_18_18_ge

/-- info: 'BoxFree.rho_20_20_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_20_20_ge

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

/-- info: 'BoxFree.rho_4m_sub_1_eq_of_design' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4m_sub_1_eq_of_design

/-- info: 'BoxFree.rho_prime_pow_4m_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_prime_pow_4m_sub_1

/-- info: 'BoxFree.rectCount_conferenceMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rectCount_conferenceMatrix

/-- info: 'BoxFree.rho_4m_add_1_eq_of_srg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_4m_add_1_eq_of_srg

/-- info: 'BoxFree.rho_prime_pow_4m_add_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_prime_pow_4m_add_1

/-- info: 'BoxFree.rho_9_9_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_9_9_eq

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

/-- info: 'BoxFree.rho_16_16_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_16_16_le

/-- info: 'BoxFree.rho_18_18_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_18_18_le

/-- info: 'BoxFree.rho_20_20_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_20_20_le

/-- info: 'BoxFree.rho_21_21_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_21_21_le

/-- info: 'BoxFree.fano42_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fano42_isBoxFree

/-- info: 'BoxFree.N_7_7_le_42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_7_7_le_42

/-- info: 'BoxFree.grid3x8x84_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid3x8x84_isBoxFree

/-- info: 'BoxFree.N_3_8_le_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_3_8_le_84

/-- info: 'BoxFree.grid4x8x84_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid4x8x84_isBoxFree

/-- info: 'BoxFree.N_4_8_le_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_4_8_le_84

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

/-- info: 'BoxFree.grid16x16x18_isBoxFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid16x16x18_isBoxFree

/-- info: 'BoxFree.exists_isBoxFree_of_le_16_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_isBoxFree_of_le_16_18

/-- info: 'BoxFree.grid17x17x17_boxCount_eq_220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid17x17x17_boxCount_eq_220

/-- info: 'BoxFree.mCube_17_le_220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mCube_17_le_220

/-- info: 'BoxFree.colorRectCount_eq_card_monoRect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms colorRectCount_eq_card_monoRect

/-- info: 'BoxFree.rho_5_7_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rho_5_7_eq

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
