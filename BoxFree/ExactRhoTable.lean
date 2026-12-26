import BoxFree.HadamardRho
import BoxFree.Cube16

/-!
# Complete Exact `12 × 12` Table of `ρ(a, b)` & Improved Table 4 Upper Bounds

Using a sound bitwise row-mask rectangle counter (`rectCountOfRows`), we
kernel-verify explicit 2D witnesses for all 32 annealing-witness entries of
the 34 new pairs beyond `[AM2026, Table 2]` completing the `12 × 12` table of
`ρ(a, b)` (`3 ≤ a ≤ b ≤ 12`, with `(9, 9)` and `(11, 11)` proved algebraically in `HadamardRho`), plus
`ρ(14, 14) = 672` and all four improved empirical upper bounds for Alm & Miller
Table 4 (`ρ(16,16) ≤ 1250`, `ρ(18,18) ≤ 2132`, `ρ(20,20) ≤ 3418`, `ρ(21,21) ≤ 4257`,
joining exact `ρ(17,17) = 1664` and `ρ(19,19) = 2736` from `HadamardRho`).
We also verify that every layer of `cube16Coloring` contains exactly `1344`
monochromatic rectangles.
-/

namespace BoxFree

/-- Decode a 2D coloring from row bitmasks `R : Fin a → ℕ`. -/
def coloring2DOfRows {a b : ℕ} (R : Fin a → ℕ) : Coloring2D a b :=
  fun x y => (R x).testBit y.1

/-- Count `1`-bits of `m` in positions `0 .. b - 1`. -/
def popcountN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, m => (if m.testBit b then 1 else 0) + popcountN b m

private lemma popcountN_eq_card (b m : ℕ) :
    popcountN b m = (Finset.univ.filter (fun y : Fin b => m.testBit y.1 = true)).card := by
  induction b with
  | zero => simp [popcountN]
  | succ k ih =>
    rw [popcountN, ih]
    simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

/-- Fast exact rectangle counter on row bitmasks `R : Fin a → ℕ`. -/
def rectCountOfRows (a b : ℕ) (R : Fin a → ℕ) : ℕ :=
  let full := 2 ^ b - 1
  ((List.finRange a).map fun x₁ =>
    ((List.finRange a).map fun x₂ =>
      if x₁ < x₂ then
        let c1 := popcountN b (R x₁ &&& R x₂)
        let c0 := popcountN b ((full ^^^ (R x₁ &&& full)) &&& (full ^^^ (R x₂ &&& full)))
        c1.choose 2 + c0.choose 2
      else 0).sum).sum

private lemma testBit_full2D {b y : ℕ} (hy : y < b) : (2 ^ b - 1).testBit y = true := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hy

/-- Soundness: `rectCount (coloring2DOfRows R) = rectCountOfRows a b R`! -/
theorem rectCount_coloring2DOfRows {a b : ℕ} (R : Fin a → ℕ) :
    rectCount (coloring2DOfRows (b := b) R) = rectCountOfRows a b R := by
  rw [← rectCount_transpose, rectCount_eq_sum_kCol_choose]
  unfold rectCountOfRows
  have hlist : ∀ (g : Fin a → Fin a → ℕ),
      ((List.finRange a).map fun x₁ =>
        ((List.finRange a).map fun x₂ => if x₁ < x₂ then g x₁ x₂ else 0).sum).sum =
      ∑ p ∈ orderedPairs a, g p.1 p.2 := by
    intro g
    have h1 : ∀ (h : Fin a → ℕ), ((List.finRange a).map h).sum = ∑ x : Fin a, h x := by
      intro h; simp [Fin.sum_univ_def]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    rfl
  rw [hlist]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hc1 : kCol (transpose2D (coloring2DOfRows (b := b) R)) true p.1 p.2 =
      popcountN b (R p.1 &&& R p.2) := by
    rw [popcountN_eq_card]
    unfold kCol transpose2D coloring2DOfRows
    congr 1; ext y; simp [Nat.testBit_and]
  have hc0 : kCol (transpose2D (coloring2DOfRows (b := b) R)) false p.1 p.2 =
      popcountN b (((2 ^ b - 1) ^^^ (R p.1 &&& (2 ^ b - 1))) &&&
                   ((2 ^ b - 1) ^^^ (R p.2 &&& (2 ^ b - 1)))) := by
    rw [popcountN_eq_card]
    unfold kCol transpose2D coloring2DOfRows
    congr 1; ext y
    have hf := testBit_full2D y.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Nat.testBit_xor, hf, Bool.and_true]
    cases (R p.1).testBit y.1 <;> cases (R p.2).testBit y.1 <;> simp
  rw [hc1, hc0]

lemma rho_le_of_rows {a b k : ℕ} (R : Fin a → ℕ) (h : rectCountOfRows a b R = k) :
    rho a b ≤ k := by
  rw [← h, ← rectCount_coloring2DOfRows R]
  exact rho_le _

private lemma rho_ge_plain {a b : ℕ} (q : ℤ) (k : ℕ)
    (hk : 2 * (k : ℤ) ≤ 2 * q * (a * ((b / 2).choose 2 + (b - b / 2).choose 2) : ℤ) -
                        2 * (b.choose 2 : ℤ) * q * (q + 1)) :
    k ≤ rho a b := by
  refine le_rho (fun f => ?_)
  have h := plain_convex_bound_int f q
  omega

private def rhoRows_3_9 : Fin 3 → ℕ
  | ⟨0, _⟩ => 218
  | ⟨1, _⟩ => 300
  | ⟨2, _⟩ => 337

theorem rho_3_9_eq : rho 3 9 = 3 :=
  le_antisymm (rho_le_of_rows rhoRows_3_9 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 3 (by decide))

private def rhoRows_3_10 : Fin 3 → ℕ
  | ⟨0, _⟩ => 331
  | ⟨1, _⟩ => 624
  | ⟨2, _⟩ => 917

theorem rho_3_10_eq : rho 3 10 = 4 :=
  le_antisymm (rho_le_of_rows rhoRows_3_10 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 4 (by decide))

private def rhoRows_3_11 : Fin 3 → ℕ
  | ⟨0, _⟩ => 1571
  | ⟨1, _⟩ => 920
  | ⟨2, _⟩ => 1148

theorem rho_3_11_eq : rho 3 11 = 5 :=
  le_antisymm (rho_le_of_rows rhoRows_3_11 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 5 (by decide))

private def rhoRows_3_12 : Fin 3 → ℕ
  | ⟨0, _⟩ => 221
  | ⟨1, _⟩ => 3504
  | ⟨2, _⟩ => 2606

theorem rho_3_12_eq : rho 3 12 = 6 :=
  le_antisymm (rho_le_of_rows rhoRows_3_12 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 6 (by decide))

private def rhoRows_4_9 : Fin 4 → ℕ
  | ⟨0, _⟩ => 389
  | ⟨1, _⟩ => 312
  | ⟨2, _⟩ => 78
  | ⟨3, _⟩ => 243

theorem rho_4_9_eq : rho 4 9 = 6 :=
  le_antisymm (rho_le_of_rows rhoRows_4_9 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 6 (by decide))

private def rhoRows_4_10 : Fin 4 → ℕ
  | ⟨0, _⟩ => 170
  | ⟨1, _⟩ => 976
  | ⟨2, _⟩ => 311
  | ⟨3, _⟩ => 589

theorem rho_4_10_eq : rho 4 10 = 8 :=
  le_antisymm (rho_le_of_rows rhoRows_4_10 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 8 (by decide))

private def rhoRows_4_11 : Fin 4 → ℕ
  | ⟨0, _⟩ => 372
  | ⟨1, _⟩ => 1203
  | ⟨2, _⟩ => 909
  | ⟨3, _⟩ => 1610

theorem rho_4_11_eq : rho 4 11 = 10 :=
  le_antisymm (rho_le_of_rows rhoRows_4_11 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 10 (by decide))

private def rhoRows_4_12 : Fin 4 → ℕ
  | ⟨0, _⟩ => 2529
  | ⟨1, _⟩ => 1134
  | ⟨2, _⟩ => 3605
  | ⟨3, _⟩ => 922

theorem rho_4_12_eq : rho 4 12 = 12 :=
  le_antisymm (rho_le_of_rows rhoRows_4_12 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 12 (by decide))

private def rhoRows_5_9 : Fin 5 → ℕ
  | ⟨0, _⟩ => 271
  | ⟨1, _⟩ => 456
  | ⟨2, _⟩ => 57
  | ⟨3, _⟩ => 372
  | ⟨4, _⟩ => 211

theorem rho_5_9_eq : rho 5 9 = 16 :=
  le_antisymm (rho_le_of_rows rhoRows_5_9 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 16 (by decide))

private def rhoRows_5_10 : Fin 5 → ℕ
  | ⟨0, _⟩ => 62
  | ⟨1, _⟩ => 842
  | ⟨2, _⟩ => 932
  | ⟨3, _⟩ => 205
  | ⟨4, _⟩ => 659

theorem rho_5_10_eq : rho 5 10 = 20 :=
  le_antisymm (rho_le_of_rows rhoRows_5_10 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 1 20 (by decide))

private def rhoRows_5_11 : Fin 5 → ℕ
  | ⟨0, _⟩ => 1607
  | ⟨1, _⟩ => 348
  | ⟨2, _⟩ => 1266
  | ⟨3, _⟩ => 569
  | ⟨4, _⟩ => 1445

theorem rho_5_11_eq : rho 5 11 = 28 :=
  le_antisymm (rho_le_of_rows rhoRows_5_11 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 2 28 (by decide))

private def rhoRows_5_12 : Fin 5 → ℕ
  | ⟨0, _⟩ => 567
  | ⟨1, _⟩ => 477
  | ⟨2, _⟩ => 3504
  | ⟨3, _⟩ => 3398
  | ⟨4, _⟩ => 1674

theorem rho_5_12_eq : rho 5 12 = 36 :=
  le_antisymm (rho_le_of_rows rhoRows_5_12 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 2 36 (by decide))

private def rhoRows_6_9 : Fin 6 → ℕ
  | ⟨0, _⟩ => 342
  | ⟨1, _⟩ => 312
  | ⟨2, _⟩ => 481
  | ⟨3, _⟩ => 39
  | ⟨4, _⟩ => 155
  | ⟨5, _⟩ => 204

theorem rho_6_9_eq : rho 6 9 = 24 :=
  le_antisymm (rho_le_of_rows rhoRows_6_9 (by decide)) (rho_ge_plain 1 24 (by decide))

private def rhoRows_6_10 : Fin 6 → ℕ
  | ⟨0, _⟩ => 541
  | ⟨1, _⟩ => 314
  | ⟨2, _⟩ => 968
  | ⟨3, _⟩ => 241
  | ⟨4, _⟩ => 327
  | ⟨5, _⟩ => 678

theorem rho_6_10_eq : rho 6 10 = 30 :=
  le_antisymm (rho_le_of_rows rhoRows_6_10 (by decide)) (rho_ge_plain 1 30 (by decide))

private def rhoRows_6_11 : Fin 6 → ℕ
  | ⟨0, _⟩ => 700
  | ⟨1, _⟩ => 1265
  | ⟨2, _⟩ => 1610
  | ⟨3, _⟩ => 1797
  | ⟨4, _⟩ => 411
  | ⟨5, _⟩ => 358

theorem rho_6_11_eq : rho 6 11 = 42 :=
  le_antisymm (rho_le_of_rows rhoRows_6_11 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 2 42 (by decide))

private def rhoRows_6_12 : Fin 6 → ℕ
  | ⟨0, _⟩ => 62
  | ⟨1, _⟩ => 1677
  | ⟨2, _⟩ => 3304
  | ⟨3, _⟩ => 2389
  | ⟨4, _⟩ => 3858
  | ⟨5, _⟩ => 995

theorem rho_6_12_eq : rho 6 12 = 54 :=
  le_antisymm (rho_le_of_rows rhoRows_6_12 (by decide)) (by rw [rho_comm]; exact rho_ge_plain 2 54 (by decide))

private def rhoRows_7_9 : Fin 7 → ℕ
  | ⟨0, _⟩ => 422
  | ⟨1, _⟩ => 218
  | ⟨2, _⟩ => 279
  | ⟨3, _⟩ => 197
  | ⟨4, _⟩ => 393
  | ⟨5, _⟩ => 61
  | ⟨6, _⟩ => 368

theorem rho_7_9_eq : rho 7 9 = 42 :=
  le_antisymm (rho_le_of_rows rhoRows_7_9 (by decide)) rho_7_9_ge

private def rhoRows_7_10 : Fin 7 → ℕ
  | ⟨0, _⟩ => 681
  | ⟨1, _⟩ => 844
  | ⟨2, _⟩ => 818
  | ⟨3, _⟩ => 188
  | ⟨4, _⟩ => 103
  | ⟨5, _⟩ => 465
  | ⟨6, _⟩ => 398

theorem rho_7_10_eq : rho 7 10 = 54 :=
  le_antisymm (rho_le_of_rows rhoRows_7_10 (by decide)) rho_7_10_ge

private def rhoRows_7_11 : Fin 7 → ℕ
  | ⟨0, _⟩ => 103
  | ⟨1, _⟩ => 157
  | ⟨2, _⟩ => 841
  | ⟨3, _⟩ => 426
  | ⟨4, _⟩ => 1272
  | ⟨5, _⟩ => 1734
  | ⟨6, _⟩ => 1844

theorem rho_7_11_eq : rho 7 11 = 72 :=
  le_antisymm (rho_le_of_rows rhoRows_7_11 (by decide)) rho_7_11_ge

private def rhoRows_7_12 : Fin 7 → ℕ
  | ⟨0, _⟩ => 3040
  | ⟨1, _⟩ => 3860
  | ⟨2, _⟩ => 2205
  | ⟨3, _⟩ => 2347
  | ⟨4, _⟩ => 1478
  | ⟨5, _⟩ => 723
  | ⟨6, _⟩ => 1594

theorem rho_7_12_eq : rho 7 12 = 90 :=
  le_antisymm (rho_le_of_rows rhoRows_7_12 (by decide)) rho_7_12_ge

private def rhoRows_8_9 : Fin 8 → ℕ
  | ⟨0, _⟩ => 210
  | ⟨1, _⟩ => 355
  | ⟨2, _⟩ => 332
  | ⟨3, _⟩ => 117
  | ⟨4, _⟩ => 58
  | ⟨5, _⟩ => 409
  | ⟨6, _⟩ => 143
  | ⟨7, _⟩ => 420

theorem rho_8_9_eq : rho 8 9 = 56 :=
  le_antisymm (rho_le_of_rows rhoRows_8_9 (by decide)) rho_8_9_ge

private def rhoRows_8_10 : Fin 8 → ℕ
  | ⟨0, _⟩ => 295
  | ⟨1, _⟩ => 539
  | ⟨2, _⟩ => 457
  | ⟨3, _⟩ => 852
  | ⟨4, _⟩ => 930
  | ⟨5, _⟩ => 241
  | ⟨6, _⟩ => 620
  | ⟨7, _⟩ => 158

theorem rho_8_10_eq : rho 8 10 = 72 :=
  le_antisymm (rho_le_of_rows rhoRows_8_10 (by decide)) rho_8_10_ge

private def rhoRows_8_11 : Fin 8 → ℕ
  | ⟨0, _⟩ => 1565
  | ⟨1, _⟩ => 868
  | ⟨2, _⟩ => 1489
  | ⟨3, _⟩ => 299
  | ⟨4, _⟩ => 1768
  | ⟨5, _⟩ => 691
  | ⟨6, _⟩ => 1414
  | ⟨7, _⟩ => 94

theorem rho_8_11_eq : rho 8 11 = 96 :=
  le_antisymm (rho_le_of_rows rhoRows_8_11 (by decide)) rho_8_11_ge

private def rhoRows_8_12 : Fin 8 → ℕ
  | ⟨0, _⟩ => 2776
  | ⟨1, _⟩ => 3341
  | ⟨2, _⟩ => 2418
  | ⟨3, _⟩ => 95
  | ⟨4, _⟩ => 741
  | ⟨5, _⟩ => 1926
  | ⟨6, _⟩ => 1457
  | ⟨7, _⟩ => 3626

theorem rho_8_12_eq : rho 8 12 = 120 :=
  le_antisymm (rho_le_of_rows rhoRows_8_12 (by decide)) rho_8_12_ge

private def rhoRows_9_10 : Fin 9 → ℕ
  | ⟨0, _⟩ => 242
  | ⟨1, _⟩ => 331
  | ⟨2, _⟩ => 143
  | ⟨3, _⟩ => 659
  | ⟨4, _⟩ => 810
  | ⟨5, _⟩ => 964
  | ⟨6, _⟩ => 604
  | ⟨7, _⟩ => 737
  | ⟨8, _⟩ => 309

theorem rho_9_10_eq : rho 9 10 = 104 :=
  le_antisymm (rho_le_of_rows rhoRows_9_10 (by decide)) rho_9_10_ge

private def rhoRows_9_11 : Fin 9 → ℕ
  | ⟨0, _⟩ => 1827
  | ⟨1, _⟩ => 977
  | ⟨2, _⟩ => 365
  | ⟨3, _⟩ => 151
  | ⟨4, _⟩ => 1226
  | ⟨5, _⟩ => 1464
  | ⟨6, _⟩ => 570
  | ⟨7, _⟩ => 1652
  | ⟨8, _⟩ => 908

theorem rho_9_11_eq : rho 9 11 = 136 :=
  le_antisymm (rho_le_of_rows rhoRows_9_11 (by decide)) rho_9_11_ge

private def rhoRows_9_12 : Fin 9 → ℕ
  | ⟨0, _⟩ => 2261
  | ⟨1, _⟩ => 250
  | ⟨2, _⟩ => 1449
  | ⟨3, _⟩ => 1904
  | ⟨4, _⟩ => 2603
  | ⟨5, _⟩ => 1055
  | ⟨6, _⟩ => 3724
  | ⟨7, _⟩ => 966
  | ⟨8, _⟩ => 2358

theorem rho_9_12_eq : rho 9 12 = 168 :=
  le_antisymm (rho_le_of_rows rhoRows_9_12 (by decide)) rho_9_12_ge

private def rhoRows_10_10 : Fin 10 → ℕ
  | ⟨0, _⟩ => 714
  | ⟨1, _⟩ => 604
  | ⟨2, _⟩ => 229
  | ⟨3, _⟩ => 781
  | ⟨4, _⟩ => 47
  | ⟨5, _⟩ => 689
  | ⟨6, _⟩ => 406
  | ⟨7, _⟩ => 339
  | ⟨8, _⟩ => 440
  | ⟨9, _⟩ => 866

theorem rho_10_10_eq : rho 10 10 = 130 :=
  le_antisymm (rho_le_of_rows rhoRows_10_10 (by decide)) rho_10_10_ge

private def rhoRows_10_11 : Fin 10 → ℕ
  | ⟨0, _⟩ => 317
  | ⟨1, _⟩ => 1582
  | ⟨2, _⟩ => 1173
  | ⟨3, _⟩ => 1816
  | ⟨4, _⟩ => 931
  | ⟨5, _⟩ => 598
  | ⟨6, _⟩ => 1508
  | ⟨7, _⟩ => 713
  | ⟨8, _⟩ => 1347
  | ⟨9, _⟩ => 250

theorem rho_10_11_eq : rho 10 11 = 170 :=
  le_antisymm (rho_le_of_rows rhoRows_10_11 (by decide)) rho_10_11_ge

private def rhoRows_10_12 : Fin 10 → ℕ
  | ⟨0, _⟩ => 1738
  | ⟨1, _⟩ => 2141
  | ⟨2, _⟩ => 2830
  | ⟨3, _⟩ => 693
  | ⟨4, _⟩ => 1142
  | ⟨5, _⟩ => 1848
  | ⟨6, _⟩ => 2532
  | ⟨7, _⟩ => 3219
  | ⟨8, _⟩ => 3905
  | ⟨9, _⟩ => 427

theorem rho_10_12_eq : rho 10 12 = 210 :=
  le_antisymm (rho_le_of_rows rhoRows_10_12 (by decide)) rho_10_12_ge

private def rhoRows_11_12 : Fin 11 → ℕ
  | ⟨0, _⟩ => 1265
  | ⟨1, _⟩ => 350
  | ⟨2, _⟩ => 3040
  | ⟨3, _⟩ => 3468
  | ⟨4, _⟩ => 3130
  | ⟨5, _⟩ => 2699
  | ⟨6, _⟩ => 1817
  | ⟨7, _⟩ => 1734
  | ⟨8, _⟩ => 1319
  | ⟨9, _⟩ => 700
  | ⟨10, _⟩ => 2645

theorem rho_11_12_eq : rho 11 12 = 270 :=
  le_antisymm (rho_le_of_rows rhoRows_11_12 (by decide)) rho_11_12_ge

private def rhoRows_12_12 : Fin 12 → ℕ
  | ⟨0, _⟩ => 2676
  | ⟨1, _⟩ => 3610
  | ⟨2, _⟩ => 1956
  | ⟨3, _⟩ => 3432
  | ⟨4, _⟩ => 3213
  | ⟨5, _⟩ => 1266
  | ⟨6, _⟩ => 559
  | ⟨7, _⟩ => 2755
  | ⟨8, _⟩ => 2481
  | ⟨9, _⟩ => 1351
  | ⟨10, _⟩ => 414
  | ⟨11, _⟩ => 857

theorem rho_12_12_eq : rho 12 12 = 324 :=
  le_antisymm (rho_le_of_rows rhoRows_12_12 (by decide)) rho_12_12_ge

private def rhoRows_14_14 : Fin 14 → ℕ
  | ⟨0, _⟩ => 5430
  | ⟨1, _⟩ => 7747
  | ⟨2, _⟩ => 10130
  | ⟨3, _⟩ => 15656
  | ⟨4, _⟩ => 8675
  | ⟨5, _⟩ => 13397
  | ⟨6, _⟩ => 3257
  | ⟨7, _⟩ => 14478
  | ⟨8, _⟩ => 2395
  | ⟨9, _⟩ => 4856
  | ⟨10, _⟩ => 1996
  | ⟨11, _⟩ => 10868
  | ⟨12, _⟩ => 8751
  | ⟨13, _⟩ => 7045

theorem rho_14_14_eq : rho 14 14 = 672 :=
  le_antisymm (rho_le_of_rows rhoRows_14_14 (by decide)) rho_14_14_ge

private def rhoRows_16_16 (i : Fin 16) : ℕ :=
  match i.1 with
  | 0 => 45611
  | 1 => 21236
  | 2 => 11094
  | 3 => 20131
  | 4 => 7656
  | 5 => 9459
  | 6 => 20879
  | 7 => 34637
  | 8 => 26424
  | 9 => 60104
  | 10 => 15389
  | 11 => 51262
  | 12 => 62534
  | 13 => 55633
  | 14 => 38802
  | _ => 43429

theorem rho_16_16_le : rho 16 16 ≤ 1250 :=
  rho_le_of_rows rhoRows_16_16 (by decide)

private def rhoRows_18_18 (i : Fin 18) : ℕ :=
  match i.1 with
  | 0 => 238290
  | 1 => 15131
  | 2 => 157261
  | 3 => 117390
  | 4 => 186453
  | 5 => 29878
  | 6 => 167083
  | 7 => 111885
  | 8 => 217546
  | 9 => 115827
  | 10 => 225953
  | 11 => 169766
  | 12 => 216468
  | 13 => 190776
  | 14 => 76135
  | 15 => 49088
  | 16 => 1021
  | _ => 73336

theorem rho_18_18_le : rho 18 18 ≤ 2132 :=
  rho_le_of_rows rhoRows_18_18 (by decide)

private def rhoRows_20_20 (i : Fin 20) : ℕ :=
  match i.1 with
  | 0 => 632347
  | 1 => 727339
  | 2 => 159277
  | 3 => 977034
  | 4 => 57176
  | 5 => 621232
  | 6 => 487768
  | 7 => 986694
  | 8 => 122051
  | 9 => 771380
  | 10 => 142294
  | 11 => 505248
  | 12 => 430647
  | 13 => 794005
  | 14 => 362748
  | 15 => 848453
  | 16 => 537838
  | 17 => 689129
  | 18 => 288115
  | _ => 344975

theorem rho_20_20_le : rho 20 20 ≤ 3418 :=
  rho_le_of_rows rhoRows_20_20 (by decide)

private def rhoRows_21_21 (i : Fin 21) : ℕ :=
  match i.1 with
  | 0 => 193925
  | 1 => 1032688
  | 2 => 73146
  | 3 => 1203048
  | 4 => 2038977
  | 5 => 1586132
  | 6 => 1339056
  | 7 => 337741
  | 8 => 577230
  | 9 => 842521
  | 10 => 1983774
  | 11 => 1346023
  | 12 => 1614969
  | 13 => 1437898
  | 14 => 1814274
  | 15 => 431734
  | 16 => 223319
  | 17 => 926379
  | 18 => 1278621
  | 19 => 1030188
  | _ => 1659431

theorem rho_21_21_le : rho 21 21 ≤ 4257 :=
  rho_le_of_rows rhoRows_21_21 (by decide)

/-! ### Exact Per-Layer Rectangle Count of `cube16Coloring` -/

private def cube16LayerRows (z x : Fin 16) : ℕ :=
  (List.finRange 16).foldl (fun acc y => if cube16Coloring x y z then acc + 2 ^ y.1 else acc) 0

private lemma coloring2DOfRows_cube16LayerRows (z : Fin 16) :
    coloring2DOfRows (b := 16) (cube16LayerRows z) = layer cube16Coloring z := by
  funext x y
  revert z x y
  decide

/-- Every z-layer of the `𝔽₈ × 𝔽₂` `[16]³` coloring contains exactly `1344` monochromatic rectangles. -/
theorem cube16_layer_rectCount (z : Fin 16) :
    rectCount (layer cube16Coloring z) = 1344 := by
  rw [← coloring2DOfRows_cube16LayerRows z, rectCount_coloring2DOfRows]
  revert z
  decide

/-! ### Direct Kernel Verification of the Three Raw Diagonal Certificate Files
(`certs/rho2d/rho_9x9.txt`, `rho_13x13.txt`, `rho_17x17.txt`)

Whereas `HadamardRho.lean` proves `ρ(9,9)=80`, `ρ(13,13)=486`, and `ρ(17,17)=1664`
algebraically via Paley conference graphs over `𝔽_q`, the three raw annealing
certificate files in `certs/rho2d/` are distinct optimal witnesses. Verifying their
exact row masks directly closes 40/40 bit-for-bit Lean-kernel coverage of `certs/rho2d/`. -/

private def rhoRows_9_9 (i : Fin 9) : ℕ :=
  match i.1 with
  | 0 => 53
  | 1 => 230
  | 2 => 217
  | 3 => 396
  | 4 => 361
  | 5 => 338
  | 6 => 58
  | 7 => 79
  | _ => 387

theorem rho_9_9_witness_rectCount :
    rectCount (coloring2DOfRows (b := 9) rhoRows_9_9) = 80 := by
  rw [rectCount_coloring2DOfRows]; decide

private def rhoRows_13_13 (i : Fin 13) : ℕ :=
  match i.1 with
  | 0 => 6300
  | 1 => 7722
  | 2 => 3522
  | 3 => 4462
  | 4 => 2103
  | 5 => 4807
  | 6 => 6993
  | 7 => 2793
  | 8 => 954
  | 9 => 1652
  | 10 => 1115
  | 11 => 5537
  | _ => 3853

theorem rho_13_13_witness_rectCount :
    rectCount (coloring2DOfRows (b := 13) rhoRows_13_13) = 486 := by
  rw [rectCount_coloring2DOfRows]; decide

private def rhoRows_17_17 (i : Fin 17) : ℕ :=
  match i.1 with
  | 0 => 58492
  | 1 => 80973
  | 2 => 96033
  | 3 => 85474
  | 4 => 109094
  | 5 => 13034
  | 6 => 40844
  | 7 => 10135
  | 8 => 111056
  | 9 => 56914
  | 10 => 99515
  | 11 => 86814
  | 12 => 115397
  | 13 => 37223
  | 14 => 2937
  | 15 => 59659
  | _ => 22709

theorem rho_17_17_witness_rectCount :
    rectCount (coloring2DOfRows (b := 17) rhoRows_17_17) = 1664 := by
  rw [rectCount_coloring2DOfRows]; decide

end BoxFree
