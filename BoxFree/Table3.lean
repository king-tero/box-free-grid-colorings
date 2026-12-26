import BoxFree.ParityBound
import BoxFree.Cube16
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent Lean-Verified Bounds for `N(a, b)` (Alm & Miller Table 3) and `[16]³` Extensions

We establish:
1. **Exact `N(7, 7) = 42`** (independent Lean-verified proof; prior: Genkin 2026, v1):
   pure algebraic proof via the Fano `(7, 3, 1)` incidence matrix and the sharply
   2-homogeneous Frobenius group `F₂₁ = ℤ₇ ⋊ {1, 2, 4}` plus color complementation
   (all 882 slots packed once), paired with `ρ(7, 7) ≥ 21`.
2. **Exact `N(3, 8) = 84` and `N(4, 8) = 84`** (independent Lean-verified proofs;
   prior: Genkin 2026, v1): kernel-verified 100%-packed witnesses paired with
   `ρ(3, 8) ≥ 2` and `ρ(4, 8) ≥ 4`.
3. **Independent Lean-Verified Lower Bounds** (superseded prior to v1 by Genkin v1–v3,
   Lyons, and FlareZ123): `N(6, 7) ≥ 48`, `N(6, 8) ≥ 43` (hence `N(5, 8) ≥ 43`),
   `N(7, 8) ≥ 26`, and `N(8, 8) ≥ 21`, all kernel-verified via sound bitwise column-mask
   collision checking (`m &&& (m - 1) = 0`), via pure kernel reduction.
4. **New Frozen-Core Extensions of `[16]³`**: box-free `[16] × [16] × [18]`
   (`N(a, b) ≥ 18` for all `a, b ≤ 16`) and a 220-box coloring of `[17]³` (`m(17) ≤ 220`),
   both with kernel-verified cell-by-cell agreement on `[16]³`.
-/

namespace BoxFree

/-! ### Part 1: Pure Algebraic Proof of `N(7, 7) = 42` via Fano Plane and `F₂₁` -/

/-- Fano `(7, 3, 1)` incidence matrix: `1` iff `(y - x) mod 7 ∈ {1, 2, 4}`. -/
def fanoMat (x y : Fin 7) : Bool :=
  let d := (y.1 + 7 - x.1) % 7
  d == 1 || d == 2 || d == 4

/-- Multiplier `2^a mod 7 ∈ {1, 2, 4}` for `a : Fin 3`. -/
def f21Mul (a : Fin 3) : ℕ :=
  match a.1 with
  | 0 => 1
  | 1 => 2
  | _ => 4

/-- Action of `(a, b) ∈ F₂₁ = ℤ₇ ⋊ {1, 2, 4}` on `Fin 7`: `y ↦ 2^a · y + b (mod 7)`. -/
def f21Act (a : Fin 3) (b y : Fin 7) : Fin 7 :=
  ⟨(f21Mul a * y.1 + b.1) % 7, Nat.mod_lt _ (by omega)⟩

/-- Explicit closed-form 42-layer box-free coloring of `[7] × [7] × [42]`. -/
def fano42Coloring : Coloring3D 7 7 42 := fun x y z =>
  let a : Fin 3 := ⟨(z.1 % 21) / 7, by omega⟩
  let b : Fin 7 := ⟨z.1 % 7, Nat.mod_lt _ (by omega)⟩
  let inv : Bool := decide (z.1 / 21 = 1)
  fanoMat x (f21Act a b y) ^^ inv

private lemma fanoMat_no_true_rect (x₁ x₂ y₁ y₂ : Fin 7) (hx : x₁ < x₂) (hy : y₁ ≠ y₂) :
    ¬ (fanoMat x₁ y₁ = true ∧ fanoMat x₁ y₂ = true ∧
       fanoMat x₂ y₁ = true ∧ fanoMat x₂ y₂ = true) := by
  revert x₁ x₂ y₁ y₂ hx hy; decide

private lemma fanoMat_false_cols_card_two (x₁ x₂ : Fin 7) (hx : x₁ < x₂) :
    (Finset.univ.filter (fun y : Fin 7 => fanoMat x₁ y = false ∧ fanoMat x₂ y = false)).card = 2 := by
  revert x₁ x₂ hx; decide

private lemma f21Act_injective (a : Fin 3) (b : Fin 7) : Function.Injective (f21Act a b) := by
  revert a b; decide

private lemma f21_sharply_2_homogeneous_core (a₁ a₂ : Fin 3) (b₁ b₂ y₁ y₂ : Fin 7) (hy : y₁ < y₂) :
    ((f21Act a₁ b₁ y₁ = f21Act a₂ b₂ y₁ ∧ f21Act a₁ b₁ y₂ = f21Act a₂ b₂ y₂) ∨
     (f21Act a₁ b₁ y₁ = f21Act a₂ b₂ y₂ ∧ f21Act a₁ b₁ y₂ = f21Act a₂ b₂ y₁)) →
    a₁ = a₂ ∧ b₁ = b₂ := by
  intro h
  -- Look at the signed difference mod 7: (f21Act a b y₂ - f21Act a b y₁) ≡ f21Mul a * (y₂ - y₁) (mod 7)
  have hdiff : ∀ (a : Fin 3) (b u v : Fin 7),
      ((f21Act a b v).1 + 7 - (f21Act a b u).1) % 7 = (f21Mul a * ((v.1 + 7 - u.1) % 7)) % 7 := by
    decide
  have h1 := hdiff a₁ b₁ y₁ y₂
  have h2 := hdiff a₂ b₂ y₁ y₂
  have hdy : (y₂.1 + 7 - y₁.1) % 7 ≠ 0 := by omega
  rcases h with ⟨he1, he2⟩ | ⟨he1, he2⟩
  · have hmul : (f21Mul a₁ * ((y₂.1 + 7 - y₁.1) % 7)) % 7 =
                (f21Mul a₂ * ((y₂.1 + 7 - y₁.1) % 7)) % 7 := by
      rw [← h1, ← h2, he1, he2]
    have ha : a₁ = a₂ := by
      have hkey : ∀ (u v : Fin 3) (d : Fin 7), d.1 ≠ 0 →
          (f21Mul u * d.1) % 7 = (f21Mul v * d.1) % 7 → u = v := by decide
      exact hkey a₁ a₂ ⟨(y₂.1 + 7 - y₁.1) % 7, Nat.mod_lt _ (by omega)⟩ hdy hmul
    subst ha
    have hb : b₁ = b₂ := by
      have hkey : ∀ (a : Fin 3) (u v y : Fin 7), f21Act a u y = f21Act a v y → u = v := by decide
      exact hkey a₁ b₁ b₂ y₁ he1
    exact ⟨rfl, hb⟩
  · -- Swapped case would give f21Mul a₁ * d ≡ -f21Mul a₂ * d (mod 7), impossible since -1 is a non-residue mod 7!
    have hsum : ((f21Mul a₁ + f21Mul a₂) * ((y₂.1 + 7 - y₁.1) % 7)) % 7 = 0 := by
      have hswap : ((f21Act a₂ b₂ y₁).1 + 7 - (f21Act a₂ b₂ y₂).1) % 7 =
                   (f21Mul a₁ * ((y₂.1 + 7 - y₁.1) % 7)) % 7 := by
        rw [← h1, he1, he2]
      have hadd : ∀ (p q : Fin 7), (((p.1 + 7 - q.1) % 7) + ((q.1 + 7 - p.1) % 7)) % 7 = 0 := by decide
      have hz := hadd (f21Act a₂ b₂ y₂) (f21Act a₂ b₂ y₁)
      rw [h2, hswap] at hz
      have hmod : ((f21Mul a₁ + f21Mul a₂) * ((y₂.1 + 7 - y₁.1) % 7)) % 7 =
                  (((f21Mul a₂ * ((y₂.1 + 7 - y₁.1) % 7)) % 7) +
                   ((f21Mul a₁ * ((y₂.1 + 7 - y₁.1) % 7)) % 7)) % 7 := by
        rw [add_mul, Nat.add_mod, add_comm]
      rw [hmod]; exact hz
    have himp : ∀ (u v : Fin 3) (d : Fin 7), d.1 ≠ 0 →
        ((f21Mul u + f21Mul v) * d.1) % 7 ≠ 0 := by decide
    exact absurd hsum (himp a₁ a₂ ⟨(y₂.1 + 7 - y₁.1) % 7, Nat.mod_lt _ (by omega)⟩ hdy)

/-- **Theorem (`N(7, 7) ≥ 42`)**: `fano42Coloring` is box-free. -/
theorem fano42_isBoxFree : IsBoxFree fano42Coloring := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hbox
  rcases hbox with ⟨hx, hy, hz, h112, h121, h122, h211, h212, h221, h222⟩
  let a₁ : Fin 3 := ⟨(z₁.1 % 21) / 7, by omega⟩
  let b₁ : Fin 7 := ⟨z₁.1 % 7, Nat.mod_lt _ (by omega)⟩
  let i₁ : Bool := decide (z₁.1 / 21 = 1)
  let a₂ : Fin 3 := ⟨(z₂.1 % 21) / 7, by omega⟩
  let b₂ : Fin 7 := ⟨z₂.1 % 7, Nat.mod_lt _ (by omega)⟩
  let i₂ : Bool := decide (z₂.1 / 21 = 1)
  let c : Bool := fano42Coloring x₁ y₁ z₁
  -- All 4 corners at z₁ have color c, so fanoMat at (a₁,b₁) has all 4 corners equal to c ^^ i₁
  have hbase : ∀ (a : Fin 3) (b : Fin 7) (inv : Bool),
      (fanoMat x₁ (f21Act a b y₁) ^^ inv) = c →
      (fanoMat x₁ (f21Act a b y₂) ^^ inv) = c →
      (fanoMat x₂ (f21Act a b y₁) ^^ inv) = c →
      (fanoMat x₂ (f21Act a b y₂) ^^ inv) = c →
      c = inv ∧
      fanoMat x₁ (f21Act a b y₁) = false ∧ fanoMat x₁ (f21Act a b y₂) = false ∧
      fanoMat x₂ (f21Act a b y₁) = false ∧ fanoMat x₂ (f21Act a b y₂) = false := by
    intro a b inv e1 e2 e3 e4
    have hne : f21Act a b y₁ ≠ f21Act a b y₂ := fun h => ne_of_lt hy (f21Act_injective a b h)
    have hxor : ∀ u v w : Bool, (u ^^ v) = w → u = (w ^^ v) := by decide
    have f1 := hxor _ _ _ e1
    have f2 := hxor _ _ _ e2
    have f3 := hxor _ _ _ e3
    have f4 := hxor _ _ _ e4
    cases hci : (c ^^ inv)
    · rw [hci] at f1 f2 f3 f4
      have hce : c = inv := by
        have h : ∀ u v : Bool, (u ^^ v) = false → u = v := by decide
        exact h c inv hci
      exact ⟨hce, f1, f2, f3, f4⟩
    · rw [hci] at f1 f2 f3 f4
      exact absurd ⟨f1, f2, f3, f4⟩ (fanoMat_no_true_rect x₁ x₂ (f21Act a b y₁) (f21Act a b y₂) hx hne)
  have hb1 := hbase a₁ b₁ i₁ rfl h121 h211 h221
  have hb2 := hbase a₂ b₂ i₂ h112 h122 h212 h222
  have hi : i₁ = i₂ := hb1.1.symm.trans hb2.1
  -- Both column pairs lie in the unique 2-element set S of common false columns of (x₁, x₂)
  let S : Finset (Fin 7) := Finset.univ.filter (fun y : Fin 7 => fanoMat x₁ y = false ∧ fanoMat x₂ y = false)
  have hS : S.card = 2 := fanoMat_false_cols_card_two x₁ x₂ hx
  have hne1 : f21Act a₁ b₁ y₁ ≠ f21Act a₁ b₁ y₂ := fun h => ne_of_lt hy (f21Act_injective a₁ b₁ h)
  have hne2 : f21Act a₂ b₂ y₁ ≠ f21Act a₂ b₂ y₂ := fun h => ne_of_lt hy (f21Act_injective a₂ b₂ h)
  have hsub1 : ({f21Act a₁ b₁ y₁, f21Act a₁ b₁ y₂} : Finset (Fin 7)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS, Finset.card_pair hne1])
    intro y hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl <;> simp [S, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2]
  have hsub2 : ({f21Act a₂ b₂ y₁, f21Act a₂ b₂ y₂} : Finset (Fin 7)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS, Finset.card_pair hne2])
    intro y hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl <;> simp [S, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2]
  have hpair_eq : ({f21Act a₁ b₁ y₁, f21Act a₁ b₁ y₂} : Finset (Fin 7)) =
                  {f21Act a₂ b₂ y₁, f21Act a₂ b₂ y₂} := hsub1.trans hsub2.symm
  have hmem1 : f21Act a₁ b₁ y₁ ∈ ({f21Act a₂ b₂ y₁, f21Act a₂ b₂ y₂} : Finset (Fin 7)) := by
    rw [← hpair_eq]; simp
  have hmem2 : f21Act a₁ b₁ y₂ ∈ ({f21Act a₂ b₂ y₁, f21Act a₂ b₂ y₂} : Finset (Fin 7)) := by
    rw [← hpair_eq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  have hor : (f21Act a₁ b₁ y₁ = f21Act a₂ b₂ y₁ ∧ f21Act a₁ b₁ y₂ = f21Act a₂ b₂ y₂) ∨
             (f21Act a₁ b₁ y₁ = f21Act a₂ b₂ y₂ ∧ f21Act a₁ b₁ y₂ = f21Act a₂ b₂ y₁) := by
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne1
    · left; exact ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne1
  rcases f21_sharply_2_homogeneous_core a₁ a₂ b₁ b₂ y₁ y₂ hy hor with ⟨ha, hb⟩
  have hzv1 : z₁.1 = (z₁.1 / 21) * 21 + ((z₁.1 % 21) / 7) * 7 + z₁.1 % 7 := by omega
  have hzv2 : z₂.1 = (z₂.1 / 21) * 21 + ((z₂.1 % 21) / 7) * 7 + z₂.1 % 7 := by omega
  have ha_val : (z₁.1 % 21) / 7 = (z₂.1 % 21) / 7 := congrArg Fin.val ha
  have hb_val : z₁.1 % 7 = z₂.1 % 7 := congrArg Fin.val hb
  have hi_val : z₁.1 / 21 = z₂.1 / 21 := by
    have h1 : z₁.1 < 42 := z₁.2; have h2 : z₂.1 < 42 := z₂.2
    simp only [i₁, i₂, decide_eq_decide] at hi; omega
  have hzeq : z₁.1 = z₂.1 := by omega
  exact ne_of_lt hz (Fin.ext hzeq)

/-- Exact lower bound `ρ(7, 7) ≥ 21`. -/
theorem rho_7_7_ge : 21 ≤ rho 7 7 := by
  refine le_rho (fun f => ?_)
  have h := plain_convex_bound_int f 1
  norm_num [Nat.choose] at h; omega

/-- Upper bound `N(7, 7) ≤ 42` (via `ρ(7, 7) ≥ 21`, completing exact `N(7, 7) = 42`). -/
theorem N_7_7_le_42 {c : ℕ} (f : Coloring3D 7 7 c) (hf : IsBoxFree f) : c ≤ 42 :=
  layer_le_of_rho_ge f hf rho_7_7_ge (by decide)

/-! ### Part 2: Sound Bitwise Column-Mask Kernel Verifier for Concrete 3D Witnesses -/

/-- If `m &&& (m - 1) = 0`, then `m` has at most one `1`-bit. -/
lemma not_two_bits_of_and_pred_eq_zero (m z₁ z₂ : ℕ) (hlt : z₁ < z₂)
    (h1 : m.testBit z₁ = true) (h2 : m.testBit z₂ = true) : m &&& (m - 1) ≠ 0 := by
  intro h0
  have hbit := congrArg (fun k => Nat.testBit k z₂) h0
  simp only [Nat.testBit_and, Nat.zero_testBit, h2, Bool.true_and] at hbit
  -- Show (m - 1).testBit z₂ = m.testBit z₂ because m % 2^z₂ ≥ 2^z₁ ≥ 1!
  have hrem_pos : 0 < m % 2 ^ z₂ := by
    have hmod_bit : (m % 2 ^ z₂).testBit z₁ = true := by
      rw [Nat.testBit_mod_two_pow]; simp [hlt, h1]
    by_contra hz
    have hzero : m % 2 ^ z₂ = 0 := by omega
    rw [hzero, Nat.zero_testBit] at hmod_bit
    cases hmod_bit
  have hdiv : (m - 1) / 2 ^ z₂ = m / 2 ^ z₂ := by
    have hpow : 0 < 2 ^ z₂ := Nat.two_pow_pos z₂
    have hdm : m = 2 ^ z₂ * (m / 2 ^ z₂) + m % 2 ^ z₂ := (Nat.div_add_mod m (2 ^ z₂)).symm
    have hsub : m - 1 = 2 ^ z₂ * (m / 2 ^ z₂) + (m % 2 ^ z₂ - 1) := by omega
    have hlt_r : m % 2 ^ z₂ - 1 < 2 ^ z₂ := by
      have := Nat.mod_lt m hpow; omega
    rw [hsub, Nat.mul_add_div hpow, Nat.div_eq_of_lt hlt_r, add_zero]
  have hpred : (m - 1).testBit z₂ = m.testBit z₂ := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rw [hpred, h2] at hbit
  cases hbit

/-- Decode a 3D coloring from its `a × b` column bitmasks (bit `z` = color at `(x, y, z)`). -/
def coloringOfMasks {a b c : ℕ} (M : Fin a → Fin b → ℕ) : Coloring3D a b c :=
  fun x y z => (M x y).testBit z.1

/-- Sound boolean check that `coloringOfMasks M` is box-free via `m &&& (m - 1) = 0`. -/
def checkMasksBoxFree (a b c : ℕ) (M : Fin a → Fin b → ℕ) : Bool :=
  let full := 2 ^ c - 1
  (List.finRange a).all fun x₁ =>
    (List.finRange a).all fun x₂ =>
      if x₁ < x₂ then
        (List.finRange b).all fun y₁ =>
          (List.finRange b).all fun y₂ =>
            if y₁ < y₂ then
              let m1 := M x₁ y₁ &&& M x₁ y₂ &&& M x₂ y₁ &&& M x₂ y₂ &&& full
              let m0 := (full ^^^ (M x₁ y₁ &&& full)) &&&
                        (full ^^^ (M x₁ y₂ &&& full)) &&&
                        (full ^^^ (M x₂ y₁ &&& full)) &&&
                        (full ^^^ (M x₂ y₂ &&& full))
              (m1 &&& (m1 - 1) == 0) && (m0 &&& (m0 - 1) == 0)
            else true
      else true

private lemma testBit_full {c z : ℕ} (hz : z < c) : (2 ^ c - 1).testBit z = true := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hz

/-- Soundness theorem: if `checkMasksBoxFree a b c M = true`, then `coloringOfMasks M` is box-free! -/
theorem isBoxFree_of_checkMasksBoxFree {a b c : ℕ} (M : Fin a → Fin b → ℕ)
    (hchk : checkMasksBoxFree a b c M = true) :
    IsBoxFree (coloringOfMasks (c := c) M) := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hbox
  rcases hbox with ⟨hx, hy, hz, h112, h121, h122, h211, h212, h221, h222⟩
  dsimp only [checkMasksBoxFree] at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hslot := hchk x₁ x₂
  simp only [hx, ↓reduceIte] at hslot
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hslot
  have hslot2 := hslot y₁ y₂
  simp only [hy, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hslot2
  let full := 2 ^ c - 1
  have hf1 : full.testBit z₁.1 = true := testBit_full z₁.2
  have hf2 : full.testBit z₂.1 = true := testBit_full z₂.2
  dsimp only [coloringOfMasks] at h112 h121 h122 h211 h212 h221 h222
  cases hc : (M x₁ y₁).testBit z₁.1
  · -- All 8 corners are false → both z₁ and z₂ have bit 1 in m0!
    have hm0_1 : ((full ^^^ (M x₁ y₁ &&& full)) &&&
                  (full ^^^ (M x₁ y₂ &&& full)) &&&
                  (full ^^^ (M x₂ y₁ &&& full)) &&&
                  (full ^^^ (M x₂ y₂ &&& full))).testBit z₁.1 = true := by
      simp [Nat.testBit_and, Nat.testBit_xor, hf1, hc, h121, h211, h221]
    have hm0_2 : ((full ^^^ (M x₁ y₁ &&& full)) &&&
                  (full ^^^ (M x₁ y₂ &&& full)) &&&
                  (full ^^^ (M x₂ y₁ &&& full)) &&&
                  (full ^^^ (M x₂ y₂ &&& full))).testBit z₂.1 = true := by
      simp [Nat.testBit_and, Nat.testBit_xor, hf2, hc, h112, h122, h212, h222]
    exact not_two_bits_of_and_pred_eq_zero _ z₁.1 z₂.1 hz hm0_1 hm0_2 hslot2.2
  · -- All 8 corners are true → both z₁ and z₂ have bit 1 in m1!
    have hm1_1 : (M x₁ y₁ &&& M x₁ y₂ &&& M x₂ y₁ &&& M x₂ y₂ &&& full).testBit z₁.1 = true := by
      simp [Nat.testBit_and, hf1, hc, h121, h211, h221]
    have hm1_2 : (M x₁ y₁ &&& M x₁ y₂ &&& M x₂ y₁ &&& M x₂ y₂ &&& full).testBit z₂.1 = true := by
      simp [Nat.testBit_and, hf2, hc, h112, h122, h212, h222]
    exact not_two_bits_of_and_pred_eq_zero _ z₁.1 z₂.1 hz hm1_1 hm1_2 hslot2.1

/-! ### Part 3: Kernel-Verified 3D Witnesses for Table 3 -/

private def grid3x8x84Masks : Fin 3 → Fin 8 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 10526533325607303115112048
  | ⟨0, _⟩, ⟨1, _⟩ => 14846444783017394414019000
  | ⟨0, _⟩, ⟨2, _⟩ => 2067850412902162401334628
  | ⟨0, _⟩, ⟨3, _⟩ => 18452409257262314985425035
  | ⟨0, _⟩, ⟨4, _⟩ => 4514132560577694622302756
  | ⟨0, _⟩, ⟨5, _⟩ => 5263892175820644487878447
  | ⟨0, _⟩, ⟨6, _⟩ => 12609172820517519123984085
  | ⟨0, _⟩, ⟨7, _⟩ => 9410077947554932351282135
  | ⟨1, _⟩, ⟨0, _⟩ => 8599177647831478850765255
  | ⟨1, _⟩, ⟨1, _⟩ => 15684798168301817345416585
  | ⟨1, _⟩, ⟨2, _⟩ => 17296181627589322882613930
  | ⟨1, _⟩, ⟨3, _⟩ => 10446119879142109524719447
  | ⟨1, _⟩, ⟨4, _⟩ => 16815173669937503138004058
  | ⟨1, _⟩, ⟨5, _⟩ => 4030370708640401418239028
  | ⟨1, _⟩, ⟨6, _⟩ => 2511220782608302965746614
  | ⟨1, _⟩, ⟨7, _⟩ => 2655126620110790229786729
  | ⟨2, _⟩, ⟨0, _⟩ => 10589532500757398687162248
  | ⟨2, _⟩, ⟨1, _⟩ => 3693124430349777201855079
  | ⟨2, _⟩, ⟨2, _⟩ => 9347428151874724431588179
  | ⟨2, _⟩, ⟨3, _⟩ => 2089917296539684294309228
  | ⟨2, _⟩, ⟨4, _⟩ => 17251327214220832760111501
  | ⟨2, _⟩, ⟨5, _⟩ => 16534504706889873300966353
  | ⟨2, _⟩, ⟨6, _⟩ => 7068097580738874007639050
  | ⟨2, _⟩, ⟨7, _⟩ => 10076754061761195341208766

theorem grid3x8x84_isBoxFree : IsBoxFree (coloringOfMasks (c := 84) grid3x8x84Masks) :=
  isBoxFree_of_checkMasksBoxFree grid3x8x84Masks (by decide)

private def grid4x8x84Masks : Fin 4 → Fin 8 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 16758139102009942991436441
  | ⟨0, _⟩, ⟨1, _⟩ => 13801586536403129405646374
  | ⟨0, _⟩, ⟨2, _⟩ => 5519307712769366713989727
  | ⟨0, _⟩, ⟨3, _⟩ => 18323648584375226773544292
  | ⟨0, _⟩, ⟨4, _⟩ => 5115935313305504989522677
  | ⟨0, _⟩, ⟨5, _⟩ => 411188839459886339462641
  | ⟨0, _⟩, ⟨6, _⟩ => 6834435469898420389405962
  | ⟨0, _⟩, ⟨7, _⟩ => 12398208267707988762084238
  | ⟨1, _⟩, ⟨0, _⟩ => 2639278372345001334426099
  | ⟨1, _⟩, ⟨1, _⟩ => 6381804931261128171611453
  | ⟨1, _⟩, ⟨2, _⟩ => 11442416817486865244853483
  | ⟨1, _⟩, ⟨3, _⟩ => 15667452940134202267788426
  | ⟨1, _⟩, ⟨4, _⟩ => 4347987382355952567162634
  | ⟨1, _⟩, ⟨5, _⟩ => 18778368698854990169459524
  | ⟨1, _⟩, ⟨6, _⟩ => 13113080959589423152421765
  | ⟨1, _⟩, ⟨7, _⟩ => 12898280358765881957826169
  | ⟨2, _⟩, ⟨0, _⟩ => 10962226073428710844073260
  | ⟨2, _⟩, ⟨1, _⟩ => 7995339972344372034525888
  | ⟨2, _⟩, ⟨2, _⟩ => 13954469767621550547921796
  | ⟨2, _⟩, ⟨3, _⟩ => 2133505175723427631676177
  | ⟨2, _⟩, ⟨4, _⟩ => 18002272221486295234929915
  | ⟨2, _⟩, ⟨5, _⟩ => 1731621647151711835955754
  | ⟨2, _⟩, ⟨6, _⟩ => 17356477137770735687048311
  | ⟨2, _⟩, ⟨7, _⟩ => 6293048677234910577002612
  | ⟨3, _⟩, ⟨0, _⟩ => 8325982679884478420661830
  | ⟨3, _⟩, ⟨1, _⟩ => 10506894787659503978813915
  | ⟨3, _⟩, ⟨2, _⟩ => 7769431929790351083832624
  | ⟨3, _⟩, ⟨3, _⟩ => 2561019527435276917588735
  | ⟨3, _⟩, ⟨4, _⟩ => 11219431310520380798982404
  | ⟨3, _⟩, ⟨5, _⟩ => 17764447042201545245719711
  | ⟨3, _⟩, ⟨6, _⟩ => 1381632660409554361721592
  | ⟨3, _⟩, ⟨7, _⟩ => 7096088923959352293684611

theorem grid4x8x84_isBoxFree : IsBoxFree (coloringOfMasks (c := 84) grid4x8x84Masks) :=
  isBoxFree_of_checkMasksBoxFree grid4x8x84Masks (by decide)

private def grid6x7x48Masks : Fin 6 → Fin 7 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 252455684413286
  | ⟨0, _⟩, ⟨1, _⟩ => 20511838435638
  | ⟨0, _⟩, ⟨2, _⟩ => 30842490070587
  | ⟨0, _⟩, ⟨3, _⟩ => 115753511953728
  | ⟨0, _⟩, ⟨4, _⟩ => 31834159831433
  | ⟨0, _⟩, ⟨5, _⟩ => 192826919886077
  | ⟨0, _⟩, ⟨6, _⟩ => 267699894207169
  | ⟨1, _⟩, ⟨0, _⟩ => 74799821867732
  | ⟨1, _⟩, ⟨1, _⟩ => 244478953798123
  | ⟨1, _⟩, ⟨2, _⟩ => 47660683597598
  | ⟨1, _⟩, ⟨3, _⟩ => 192299855006637
  | ⟨1, _⟩, ⟨4, _⟩ => 269019751048753
  | ⟨1, _⟩, ⟨5, _⟩ => 89710723183750
  | ⟨1, _⟩, ⟨6, _⟩ => 142870366727514
  | ⟨2, _⟩, ⟨0, _⟩ => 30723345277785
  | ⟨2, _⟩, ⟨1, _⟩ => 106941168422491
  | ⟨2, _⟩, ⟨2, _⟩ => 247007516060925
  | ⟨2, _⟩, ⟨3, _⟩ => 272808087231410
  | ⟨2, _⟩, ⟨4, _⟩ => 34688851532871
  | ⟨2, _⟩, ⟨5, _⟩ => 247500057301900
  | ⟨2, _⟩, ⟨6, _⟩ => 16491928007076
  | ⟨3, _⟩, ⟨0, _⟩ => 37369682790819
  | ⟨3, _⟩, ⟨1, _⟩ => 189363429147796
  | ⟨3, _⟩, ⟨2, _⟩ => 214769929288033
  | ⟨3, _⟩, ⟨3, _⟩ => 95327209682015
  | ⟨3, _⟩, ⟨4, _⟩ => 256473587923512
  | ⟨3, _⟩, ⟨5, _⟩ => 200862518780682
  | ⟨3, _⟩, ⟨6, _⟩ => 99000689020575
  | ⟨4, _⟩, ⟨0, _⟩ => 244515270573069
  | ⟨4, _⟩, ⟨1, _⟩ => 201881817741216
  | ⟨4, _⟩, ⟨2, _⟩ => 242623523408578
  | ⟨4, _⟩, ⟨3, _⟩ => 21964119330842
  | ⟨4, _⟩, ⟨4, _⟩ => 109062479381494
  | ⟨4, _⟩, ⟨5, _⟩ => 9126757724019
  | ⟨4, _⟩, ⟨6, _⟩ => 190246834345060
  | ⟨5, _⟩, ⟨0, _⟩ => 204561125209274
  | ⟨5, _⟩, ⟨1, _⟩ => 81247722586701
  | ⟨5, _⟩, ⟨2, _⟩ => 61520787706244
  | ⟨5, _⟩, ⟨3, _⟩ => 146272146927333
  | ⟨5, _⟩, ⟨4, _⟩ => 143346100413902
  | ⟨5, _⟩, ⟨5, _⟩ => 104397953255537
  | ⟨5, _⟩, ⟨6, _⟩ => 128115217824571

theorem grid6x7x48_isBoxFree : IsBoxFree (coloringOfMasks (c := 48) grid6x7x48Masks) :=
  isBoxFree_of_checkMasksBoxFree grid6x7x48Masks (by decide)

private def grid6x8x43Masks : Fin 6 → Fin 8 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 8347477968709
  | ⟨0, _⟩, ⟨1, _⟩ => 7525446956545
  | ⟨0, _⟩, ⟨2, _⟩ => 6452142559032
  | ⟨0, _⟩, ⟨3, _⟩ => 5465079146958
  | ⟨0, _⟩, ⟨4, _⟩ => 2506053798061
  | ⟨0, _⟩, ⟨5, _⟩ => 3854526120315
  | ⟨0, _⟩, ⟨6, _⟩ => 1260955562694
  | ⟨0, _⟩, ⟨7, _⟩ => 4582390643188
  | ⟨1, _⟩, ⟨0, _⟩ => 8145308877474
  | ⟨1, _⟩, ⟨1, _⟩ => 1145026213663
  | ⟨1, _⟩, ⟨2, _⟩ => 212565350721
  | ⟨1, _⟩, ⟨3, _⟩ => 7449732682161
  | ⟨1, _⟩, ⟨4, _⟩ => 1194665589451
  | ⟨1, _⟩, ⟨5, _⟩ => 7329785605374
  | ⟨1, _⟩, ⟨6, _⟩ => 6398548733268
  | ⟨1, _⟩, ⟨7, _⟩ => 3287333389868
  | ⟨2, _⟩, ⟨0, _⟩ => 2957614414936
  | ⟨2, _⟩, ⟨1, _⟩ => 4869715597538
  | ⟨2, _⟩, ⟨2, _⟩ => 3378179795878
  | ⟨2, _⟩, ⟨3, _⟩ => 6069549833754
  | ⟨2, _⟩, ⟨4, _⟩ => 5191622715221
  | ⟨2, _⟩, ⟨5, _⟩ => 374036747005
  | ⟨2, _⟩, ⟨6, _⟩ => 8172962096429
  | ⟨2, _⟩, ⟨7, _⟩ => 3888962412955
  | ⟨3, _⟩, ⟨0, _⟩ => 5545909156410
  | ⟨3, _⟩, ⟨1, _⟩ => 718942269425
  | ⟨3, _⟩, ⟨2, _⟩ => 6893197866199
  | ⟨3, _⟩, ⟨3, _⟩ => 3680953124740
  | ⟨3, _⟩, ⟨4, _⟩ => 8446909189528
  | ⟨3, _⟩, ⟨5, _⟩ => 3250437920514
  | ⟨3, _⟩, ⟨6, _⟩ => 2797032134763
  | ⟨3, _⟩, ⟨7, _⟩ => 1583096891495
  | ⟨4, _⟩, ⟨0, _⟩ => 443242234269
  | ⟨4, _⟩, ⟨1, _⟩ => 3942749866126
  | ⟨4, _⟩, ⟨2, _⟩ => 7615216854042
  | ⟨4, _⟩, ⟨3, _⟩ => 1369524434549
  | ⟨4, _⟩, ⟨4, _⟩ => 3236671599458
  | ⟨4, _⟩, ⟨5, _⟩ => 5885732387204
  | ⟨4, _⟩, ⟨6, _⟩ => 4777906149299
  | ⟨4, _⟩, ⟨7, _⟩ => 8278609387081
  | ⟨5, _⟩, ⟨0, _⟩ => 948726414823
  | ⟨5, _⟩, ⟨1, _⟩ => 8186398163324
  | ⟨5, _⟩, ⟨2, _⟩ => 1836976640749
  | ⟨5, _⟩, ⟨3, _⟩ => 2353439844459
  | ⟨5, _⟩, ⟨4, _⟩ => 5812356174902
  | ⟨5, _⟩, ⟨5, _⟩ => 5693760286209
  | ⟨5, _⟩, ⟨6, _⟩ => 2980874390168
  | ⟨5, _⟩, ⟨7, _⟩ => 4767886342034

theorem grid6x8x43_isBoxFree : IsBoxFree (coloringOfMasks (c := 43) grid6x8x43Masks) :=
  isBoxFree_of_checkMasksBoxFree grid6x8x43Masks (by decide)

private def grid7x8x26Masks : Fin 7 → Fin 8 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 60700866
  | ⟨0, _⟩, ⟨1, _⟩ => 1827925
  | ⟨0, _⟩, ⟨2, _⟩ => 2805579
  | ⟨0, _⟩, ⟨3, _⟩ => 55650227
  | ⟨0, _⟩, ⟨4, _⟩ => 61151864
  | ⟨0, _⟩, ⟨5, _⟩ => 57184431
  | ⟨0, _⟩, ⟨6, _⟩ => 16018748
  | ⟨0, _⟩, ⟨7, _⟩ => 8902540
  | ⟨1, _⟩, ⟨0, _⟩ => 52942116
  | ⟨1, _⟩, ⟨1, _⟩ => 47130954
  | ⟨1, _⟩, ⟨2, _⟩ => 30962565
  | ⟨1, _⟩, ⟨3, _⟩ => 31688950
  | ⟨1, _⟩, ⟨4, _⟩ => 4515550
  | ⟨1, _⟩, ⟨5, _⟩ => 3486509
  | ⟨1, _⟩, ⟨6, _⟩ => 45235859
  | ⟨1, _⟩, ⟨7, _⟩ => 51956793
  | ⟨2, _⟩, ⟨0, _⟩ => 11020218
  | ⟨2, _⟩, ⟨1, _⟩ => 36063703
  | ⟨2, _⟩, ⟨2, _⟩ => 63220015
  | ⟨2, _⟩, ⟨3, _⟩ => 1171224
  | ⟨2, _⟩, ⟨4, _⟩ => 62051909
  | ⟨2, _⟩, ⟨5, _⟩ => 13481072
  | ⟨2, _⟩, ⟨6, _⟩ => 20781797
  | ⟨2, _⟩, ⟨7, _⟩ => 58667144
  | ⟨3, _⟩, ⟨0, _⟩ => 40930391
  | ⟨3, _⟩, ⟨1, _⟩ => 22650665
  | ⟨3, _⟩, ⟨2, _⟩ => 36172190
  | ⟨3, _⟩, ⟨3, _⟩ => 26030606
  | ⟨3, _⟩, ⟨4, _⟩ => 26644985
  | ⟨3, _⟩, ⟨5, _⟩ => 48648065
  | ⟨3, _⟩, ⟨6, _⟩ => 38512998
  | ⟨3, _⟩, ⟨7, _⟩ => 32007410
  | ⟨4, _⟩, ⟨0, _⟩ => 33411952
  | ⟨4, _⟩, ⟨1, _⟩ => 28112546
  | ⟨4, _⟩, ⟨2, _⟩ => 57936492
  | ⟨4, _⟩, ⟨3, _⟩ => 43184585
  | ⟨4, _⟩, ⟨4, _⟩ => 40699297
  | ⟨4, _⟩, ⟨5, _⟩ => 21228575
  | ⟨4, _⟩, ⟨6, _⟩ => 464731
  | ⟨4, _⟩, ⟨7, _⟩ => 43666070
  | ⟨5, _⟩, ⟨0, _⟩ => 21052813
  | ⟨5, _⟩, ⟨1, _⟩ => 18311856
  | ⟨5, _⟩, ⟨2, _⟩ => 14400625
  | ⟨5, _⟩, ⟨3, _⟩ => 41849387
  | ⟨5, _⟩, ⟨4, _⟩ => 3696927
  | ⟨5, _⟩, ⟨5, _⟩ => 43665108
  | ⟨5, _⟩, ⟨6, _⟩ => 58771182
  | ⟨5, _⟩, ⟨7, _⟩ => 65379153
  | ⟨6, _⟩, ⟨0, _⟩ => 34523789
  | ⟨6, _⟩, ⟨1, _⟩ => 66066380
  | ⟨6, _⟩, ⟨2, _⟩ => 51598514
  | ⟨6, _⟩, ⟨3, _⟩ => 51146069
  | ⟨6, _⟩, ⟨4, _⟩ => 14364194
  | ⟨6, _⟩, ⟨5, _⟩ => 27634162
  | ⟨6, _⟩, ⟨6, _⟩ => 33472537
  | ⟨6, _⟩, ⟨7, _⟩ => 6468463

theorem grid7x8x26_isBoxFree : IsBoxFree (coloringOfMasks (c := 26) grid7x8x26Masks) :=
  isBoxFree_of_checkMasksBoxFree grid7x8x26Masks (by decide)

private def grid8x8x21Masks : Fin 8 → Fin 8 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 470695
  | ⟨0, _⟩, ⟨1, _⟩ => 463191
  | ⟨0, _⟩, ⟨2, _⟩ => 1620011
  | ⟨0, _⟩, ⟨3, _⟩ => 242792
  | ⟨0, _⟩, ⟨4, _⟩ => 1493712
  | ⟨0, _⟩, ⟨5, _⟩ => 647830
  | ⟨0, _⟩, ⟨6, _⟩ => 1924362
  | ⟨0, _⟩, ⟨7, _⟩ => 1574901
  | ⟨1, _⟩, ⟨0, _⟩ => 811361
  | ⟨1, _⟩, ⟨1, _⟩ => 1527182
  | ⟨1, _⟩, ⟨2, _⟩ => 1431616
  | ⟨1, _⟩, ⟨3, _⟩ => 406426
  | ⟨1, _⟩, ⟨4, _⟩ => 1639231
  | ⟨1, _⟩, ⟨5, _⟩ => 769065
  | ⟨1, _⟩, ⟨6, _⟩ => 36598
  | ⟨1, _⟩, ⟨7, _⟩ => 194499
  | ⟨2, _⟩, ⟨0, _⟩ => 813215
  | ⟨2, _⟩, ⟨1, _⟩ => 1078153
  | ⟨2, _⟩, ⟨2, _⟩ => 1771116
  | ⟨2, _⟩, ⟨3, _⟩ => 1956084
  | ⟨2, _⟩, ⟨4, _⟩ => 55202
  | ⟨2, _⟩, ⟨5, _⟩ => 1509747
  | ⟨2, _⟩, ⟨6, _⟩ => 1286597
  | ⟨2, _⟩, ⟨7, _⟩ => 1029648
  | ⟨3, _⟩, ⟨0, _⟩ => 1758758
  | ⟨3, _⟩, ⟨1, _⟩ => 1886301
  | ⟨3, _⟩, ⟨2, _⟩ => 250801
  | ⟨3, _⟩, ⟨3, _⟩ => 1390102
  | ⟨3, _⟩, ⟨4, _⟩ => 114505
  | ⟨3, _⟩, ⟨5, _⟩ => 404933
  | ⟨3, _⟩, ⟨6, _⟩ => 817386
  | ⟨3, _⟩, ⟨7, _⟩ => 1607994
  | ⟨4, _⟩, ⟨0, _⟩ => 1224940
  | ⟨4, _⟩, ⟨1, _⟩ => 1925234
  | ⟨4, _⟩, ⟨2, _⟩ => 828374
  | ⟨4, _⟩, ⟨3, _⟩ => 626097
  | ⟨4, _⟩, ⟨4, _⟩ => 414991
  | ⟨4, _⟩, ⟨5, _⟩ => 1578588
  | ⟨4, _⟩, ⟨6, _⟩ => 1231667
  | ⟨4, _⟩, ⟨7, _⟩ => 1535625
  | ⟨5, _⟩, ⟨0, _⟩ => 1430976
  | ⟨5, _⟩, ⟨1, _⟩ => 276139
  | ⟨5, _⟩, ⟨2, _⟩ => 216254
  | ⟨5, _⟩, ⟨3, _⟩ => 1762061
  | ⟨5, _⟩, ⟨4, _⟩ => 1002085
  | ⟨5, _⟩, ⟨5, _⟩ => 826266
  | ⟨5, _⟩, ⟨6, _⟩ => 1717616
  | ⟨5, _⟩, ⟨7, _⟩ => 108639
  | ⟨6, _⟩, ⟨0, _⟩ => 735578
  | ⟨6, _⟩, ⟨1, _⟩ => 1744688
  | ⟨6, _⟩, ⟨2, _⟩ => 563139
  | ⟨6, _⟩, ⟨3, _⟩ => 1494087
  | ⟨6, _⟩, ⟨4, _⟩ => 1850598
  | ⟨6, _⟩, ⟨5, _⟩ => 1294893
  | ⟨6, _⟩, ⟨6, _⟩ => 943772
  | ⟨6, _⟩, ⟨7, _⟩ => 348350
  | ⟨7, _⟩, ⟨0, _⟩ => 1173017
  | ⟨7, _⟩, ⟨1, _⟩ => 241380
  | ⟨7, _⟩, ⟨2, _⟩ => 1445151
  | ⟨7, _⟩, ⟨3, _⟩ => 551402
  | ⟨7, _⟩, ⟨4, _⟩ => 1814681
  | ⟨7, _⟩, ⟨5, _⟩ => 1340838
  | ⟨7, _⟩, ⟨6, _⟩ => 889447
  | ⟨7, _⟩, ⟨7, _⟩ => 2054464

theorem grid8x8x21_isBoxFree : IsBoxFree (coloringOfMasks (c := 21) grid8x8x21Masks) :=
  isBoxFree_of_checkMasksBoxFree grid8x8x21Masks (by decide)


/-- Lower bound `ρ(3, 8) ≥ 2`. -/
theorem rho_3_8_ge : 2 ≤ rho 3 8 := by
  rw [rho_comm]; refine le_rho (fun f => ?_)
  have h := plain_convex_bound_int f 1
  norm_num [Nat.choose] at h; omega

/-- Lower bound `ρ(4, 8) ≥ 4`. -/
theorem rho_4_8_ge : 4 ≤ rho 4 8 := by
  rw [rho_comm]; refine le_rho (fun f => ?_)
  have h := plain_convex_bound_int f 1
  norm_num [Nat.choose] at h; omega

/-- Upper bound `N(3, 8) ≤ 84` (completing exact `N(3, 8) = 84`). -/
theorem N_3_8_le_84 {c : ℕ} (f : Coloring3D 3 8 c) (hf : IsBoxFree f) : c ≤ 84 :=
  layer_le_of_rho_ge f hf rho_3_8_ge (by decide)

/-- Upper bound `N(4, 8) ≤ 84` (completing exact `N(4, 8) = 84`). -/
theorem N_4_8_le_84 {c : ℕ} (f : Coloring3D 4 8 c) (hf : IsBoxFree f) : c ≤ 84 :=
  layer_le_of_rho_ge f hf rho_4_8_ge (by decide)

/-- Corollary: `N(5, 8) ≥ 43` (from deleting one row of our verified `6 × 8 × 43` grid). -/
theorem grid5x8x43_isBoxFree :
    ∃ f : Coloring3D 5 8 43, IsBoxFree f :=
  ⟨_, IsBoxFree.subgrid _ grid6x8x43_isBoxFree (by omega) (by omega) (by omega)⟩


/-! ### Part 3: Box-Free `[16] × [16] × [18]` Extension (`N(a, b) ≥ 18` for all `a, b ≤ 16`) -/

def grid16x16x18Masks (x : Fin 16) (y : Fin 16) : ℕ :=
  match x.1 with
  | 0 => match y.1 with | 0 => 130816 | 1 => 87466 | 2 => 170342 | 3 => 115516 | 4 => 158102 | 5 => 135152 | 6 => 107866 | 7 => 144332 | 8 => 65791 | 9 => 109141 | 10 => 157337 | 11 => 81091 | 12 => 169577 | 13 => 192527 | 14 => 88741 | _ => 183347
  | 1 => match y.1 with | 0 => 109141 | 1 => 130816 | 2 => 115516 | 3 => 157337 | 4 => 135152 | 5 => 169577 | 6 => 144332 | 7 => 88741 | 8 => 87466 | 9 => 65791 | 10 => 81091 | 11 => 170342 | 12 => 192527 | 13 => 158102 | 14 => 183347 | _ => 107866
  | 2 => match y.1 with | 0 => 157337 | 1 => 81091 | 2 => 130816 | 3 => 87466 | 4 => 107866 | 5 => 183347 | 6 => 169577 | 7 => 135152 | 8 => 170342 | 9 => 115516 | 10 => 65791 | 11 => 109141 | 12 => 88741 | 13 => 144332 | 14 => 158102 | _ => 192527
  | 3 => match y.1 with | 0 => 81091 | 1 => 170342 | 2 => 109141 | 3 => 130816 | 4 => 183347 | 5 => 88741 | 6 => 135152 | 7 => 158102 | 8 => 115516 | 9 => 157337 | 10 => 87466 | 11 => 65791 | 12 => 144332 | 13 => 107866 | 14 => 192527 | _ => 169577
  | 4 => match y.1 with | 0 => 169577 | 1 => 192527 | 2 => 88741 | 3 => 144332 | 4 => 130816 | 5 => 87466 | 6 => 170342 | 7 => 81091 | 8 => 158102 | 9 => 135152 | 10 => 107866 | 11 => 183347 | 12 => 65791 | 13 => 109141 | 14 => 157337 | _ => 115516
  | 5 => match y.1 with | 0 => 192527 | 1 => 158102 | 2 => 144332 | 3 => 107866 | 4 => 109141 | 5 => 130816 | 6 => 81091 | 7 => 157337 | 8 => 135152 | 9 => 169577 | 10 => 183347 | 11 => 88741 | 12 => 87466 | 13 => 65791 | 14 => 115516 | _ => 170342
  | 6 => match y.1 with | 0 => 88741 | 1 => 183347 | 2 => 158102 | 3 => 192527 | 4 => 157337 | 5 => 115516 | 6 => 130816 | 7 => 87466 | 8 => 107866 | 9 => 144332 | 10 => 169577 | 11 => 135152 | 12 => 170342 | 13 => 81091 | 14 => 65791 | _ => 109141
  | 7 => match y.1 with | 0 => 183347 | 1 => 107866 | 2 => 192527 | 3 => 169577 | 4 => 115516 | 5 => 170342 | 6 => 109141 | 7 => 130816 | 8 => 144332 | 9 => 88741 | 10 => 135152 | 11 => 158102 | 12 => 81091 | 13 => 157337 | 14 => 87466 | _ => 65791
  | 8 => match y.1 with | 0 => 65791 | 1 => 109141 | 2 => 157337 | 3 => 81091 | 4 => 169577 | 5 => 192527 | 6 => 88741 | 7 => 183347 | 8 => 130816 | 9 => 87466 | 10 => 170342 | 11 => 115516 | 12 => 158102 | 13 => 135152 | 14 => 107866 | _ => 144332
  | 9 => match y.1 with | 0 => 87466 | 1 => 65791 | 2 => 81091 | 3 => 170342 | 4 => 192527 | 5 => 158102 | 6 => 183347 | 7 => 107866 | 8 => 109141 | 9 => 130816 | 10 => 115516 | 11 => 157337 | 12 => 135152 | 13 => 169577 | 14 => 144332 | _ => 88741
  | 10 => match y.1 with | 0 => 170342 | 1 => 115516 | 2 => 65791 | 3 => 109141 | 4 => 88741 | 5 => 144332 | 6 => 158102 | 7 => 192527 | 8 => 157337 | 9 => 81091 | 10 => 130816 | 11 => 87466 | 12 => 107866 | 13 => 183347 | 14 => 169577 | _ => 135152
  | 11 => match y.1 with | 0 => 115516 | 1 => 157337 | 2 => 87466 | 3 => 65791 | 4 => 144332 | 5 => 107866 | 6 => 192527 | 7 => 169577 | 8 => 81091 | 9 => 170342 | 10 => 109141 | 11 => 130816 | 12 => 183347 | 13 => 88741 | 14 => 135152 | _ => 158102
  | 12 => match y.1 with | 0 => 158102 | 1 => 135152 | 2 => 107866 | 3 => 183347 | 4 => 65791 | 5 => 109141 | 6 => 157337 | 7 => 115516 | 8 => 169577 | 9 => 192527 | 10 => 88741 | 11 => 144332 | 12 => 130816 | 13 => 87466 | 14 => 170342 | _ => 81091
  | 13 => match y.1 with | 0 => 135152 | 1 => 169577 | 2 => 183347 | 3 => 88741 | 4 => 87466 | 5 => 65791 | 6 => 115516 | 7 => 170342 | 8 => 192527 | 9 => 158102 | 10 => 144332 | 11 => 107866 | 12 => 109141 | 13 => 130816 | 14 => 81091 | _ => 157337
  | 14 => match y.1 with | 0 => 107866 | 1 => 144332 | 2 => 169577 | 3 => 135152 | 4 => 170342 | 5 => 81091 | 6 => 65791 | 7 => 109141 | 8 => 88741 | 9 => 183347 | 10 => 158102 | 11 => 192527 | 12 => 157337 | 13 => 115516 | 14 => 130816 | _ => 87466
  | _ => match y.1 with | 0 => 144332 | 1 => 88741 | 2 => 135152 | 3 => 158102 | 4 => 81091 | 5 => 157337 | 6 => 87466 | 7 => 65791 | 8 => 183347 | 9 => 107866 | 10 => 192527 | 11 => 169577 | 12 => 115516 | 13 => 170342 | 14 => 109141 | _ => 130816

/-- Kernel-verified box-free 2-coloring of `[16] × [16] × [18]` extending `cube16Coloring`. -/
theorem grid16x16x18_isBoxFree : IsBoxFree (coloringOfMasks (c := 18) grid16x16x18Masks) :=
  isBoxFree_of_checkMasksBoxFree grid16x16x18Masks (by decide)

/-- Kernel-verified frozen-core identity: restricting `grid16x16x18Masks` to `[16]³`
recovers `cube16Coloring` identically at every cell. -/
theorem grid16x16x18_extends_cube16 (x y z : Fin 16) :
    coloringOfMasks (c := 18) grid16x16x18Masks x y ⟨z.1, by omega⟩ = cube16Coloring x y z := by
  revert x y z
  decide

/-- Upgraded subgrid corollary: for all `a, b ≤ 16`, `[a] × [b] × [18]` admits a box-free
2-coloring (and hence `18 ≤ N(a, b)` in `ENat`). -/
theorem exists_isBoxFree_of_le_16_18 {a b : ℕ} (ha : a ≤ 16) (hb : b ≤ 16) :
    ∃ f : Coloring3D a b 18, IsBoxFree f :=
  ⟨_, IsBoxFree.subgrid _ grid16x16x18_isBoxFree ha hb le_rfl⟩

theorem NGrid_ge_18_of_le_16 {a b : ℕ} (ha : a ≤ 16) (hb : b ≤ 16) :
    (18 : ENat) ≤ NGrid a b := by
  rcases exists_isBoxFree_of_le_16_18 ha hb with ⟨f, hf⟩
  exact le_NGrid_of_isBoxFree f hf

/-- Exact `N(7, 7) = 42` in `ENat`. -/
theorem NGrid_7_7_eq_42 : NGrid 7 7 = 42 :=
  le_antisymm (NGrid_le_of_all_le (fun f hf => N_7_7_le_42 f hf))
    (le_NGrid_of_isBoxFree fano42Coloring fano42_isBoxFree)

/-- Exact `N(3, 8) = 84` in `ENat`. -/
theorem NGrid_3_8_eq_84 : NGrid 3 8 = 84 :=
  le_antisymm (NGrid_le_of_all_le (fun f hf => N_3_8_le_84 f hf))
    (le_NGrid_of_isBoxFree _ grid3x8x84_isBoxFree)

/-- Exact `N(4, 8) = 84` in `ENat`. -/
theorem NGrid_4_8_eq_84 : NGrid 4 8 = 84 :=
  le_antisymm (NGrid_le_of_all_le (fun f hf => N_4_8_le_84 f hf))
    (le_NGrid_of_isBoxFree _ grid4x8x84_isBoxFree)

/-! ### Part 4: Sound Bitwise Box Counter and Kernel-Verified `m(17) ≤ 220` -/

/-- Count `1`-bits of `m` in positions `0 .. c - 1`. -/
def popcountM : ℕ → ℕ → ℕ
  | 0, _ => 0
  | c + 1, m => (if m.testBit c then 1 else 0) + popcountM c m

private lemma popcountM_eq_card (c m : ℕ) :
    popcountM c m = (Finset.univ.filter (fun z : Fin c => m.testBit z.1 = true)).card := by
  induction c with
  | zero => simp [popcountM]
  | succ k ih =>
    rw [popcountM, ih]
    simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

/-- Fast `C(popcountM c m, 2)` short-circuiting on the 99%+ of slots with `≤ 1` bit set. -/
def choose2Pop (c m : ℕ) : ℕ :=
  if m &&& (m - 1) == 0 then 0 else let k := popcountM c m; k * (k - 1) / 2

private lemma choose2Pop_eq (c m : ℕ) : choose2Pop c m = (popcountM c m).choose 2 := by
  unfold choose2Pop
  split_ifs with h
  · rw [beq_iff_eq] at h
    rw [popcountM_eq_card]
    have hcard : (Finset.univ.filter (fun z : Fin c => m.testBit z.1 = true)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z₁ hz₁ z₂ hz₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_two_bits_of_and_pred_eq_zero m z₁.1 z₂.1 hlt hz₁ hz₂ h
      · exact not_two_bits_of_and_pred_eq_zero m z₂.1 z₁.1 hgt hz₂ hz₁ h
    have : (Finset.univ.filter (fun z : Fin c => m.testBit z.1 = true)).card = 0 ∨
           (Finset.univ.filter (fun z : Fin c => m.testBit z.1 = true)).card = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] <;> rfl
  · exact (Nat.choose_two_right (popcountM c m)).symm

/-- Exact box contribution for a fixed first row `x₁`, structured as nested `List.sum`s
so kernel reduction stays shallow (`O(a + b)` stack depth). -/
def boxCountRow (a b c : ℕ) (M : Fin a → Fin b → ℕ) (x₁ : Fin a) : ℕ :=
  let full := 2 ^ c - 1
  ((List.finRange a).map fun x₂ =>
    if x₁ < x₂ then
      ((List.finRange b).map fun y₁ =>
        ((List.finRange b).map fun y₂ =>
          if y₁ < y₂ then
            let m1 := M x₁ y₁ &&& M x₁ y₂ &&& M x₂ y₁ &&& M x₂ y₂ &&& full
            let m0 := (full ^^^ (M x₁ y₁ &&& full)) &&&
                      (full ^^^ (M x₁ y₂ &&& full)) &&&
                      (full ^^^ (M x₂ y₁ &&& full)) &&&
                      (full ^^^ (M x₂ y₂ &&& full))
            choose2Pop c m1 + choose2Pop c m0
          else 0).sum).sum
    else 0).sum

private lemma sum_map_finRange {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i :=
  (Fin.sum_univ_def g).symm

/-- Soundness theorem: `boxCount (coloringOfMasks M)` equals `∑ x₁, boxCountRow a b c M x₁`. -/
theorem boxCount_coloringOfMasks {a b c : ℕ} (M : Fin a → Fin b → ℕ) :
    boxCount (coloringOfMasks (c := c) M) = ∑ x₁ : Fin a, boxCountRow a b c M x₁ := by
  let pairVal : Fin a → Fin a → Fin b → Fin b → ℕ := fun x₁ x₂ y₁ y₂ =>
    let full := 2 ^ c - 1
    let m1 := M x₁ y₁ &&& M x₁ y₂ &&& M x₂ y₁ &&& M x₂ y₂ &&& full
    let m0 := (full ^^^ (M x₁ y₁ &&& full)) &&&
              (full ^^^ (M x₁ y₂ &&& full)) &&&
              (full ^^^ (M x₂ y₁ &&& full)) &&&
              (full ^^^ (M x₂ y₂ &&& full))
    choose2Pop c m1 + choose2Pop c m0
  have hrow : ∀ x₁ : Fin a, boxCountRow a b c M x₁ =
      ∑ x₂ : Fin a, if x₁ < x₂ then
        ∑ y₁ : Fin b, ∑ y₂ : Fin b, if y₁ < y₂ then pairVal x₁ x₂ y₁ y₂ else 0
      else 0 := by
    intro x₁
    unfold boxCountRow
    simp only [sum_map_finRange]
    rfl
  simp_rw [hrow]
  rw [boxCount_eq_sum_choose_slotMult, Fintype.sum_bool, ← Finset.sum_add_distrib,
      Finset.sum_product]
  have hslot_eq : ∀ (x₁ x₂ : Fin a) (y₁ y₂ : Fin b), x₁ < x₂ → y₁ < y₂ →
      (slotMult (coloringOfMasks (c := c) M) ((x₁, x₂), (y₁, y₂)) true).choose 2 +
      (slotMult (coloringOfMasks (c := c) M) ((x₁, x₂), (y₁, y₂)) false).choose 2 =
      pairVal x₁ x₂ y₁ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    dsimp only [pairVal]
    rw [choose2Pop_eq, choose2Pop_eq, popcountM_eq_card, popcountM_eq_card]
    have ht : slotMult (coloringOfMasks (c := c) M) ((x₁, x₂), (y₁, y₂)) true =
        (Finset.univ.filter (fun z : Fin c =>
          (M x₁ y₁ &&& M x₁ y₂ &&& M x₂ y₁ &&& M x₂ y₂ &&& (2 ^ c - 1)).testBit z.1 = true)).card := by
      unfold slotMult; congr 1; ext z
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, IsMonoRect, layer, coloringOfMasks,
        Nat.testBit_and, testBit_full z.2, Bool.and_true, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨_, _, h12, h21, h22⟩, h11⟩
        exact ⟨⟨⟨h11, by rw [h12, h11]⟩, by rw [h21, h11]⟩, by rw [h22, h11]⟩
      · rintro ⟨⟨⟨h11, h12⟩, h21⟩, h22⟩
        exact ⟨⟨hx, hy, by rw [h12, h11], by rw [h21, h11], by rw [h22, h11]⟩, h11⟩
    have hf : slotMult (coloringOfMasks (c := c) M) ((x₁, x₂), (y₁, y₂)) false =
        (Finset.univ.filter (fun z : Fin c =>
          (((2 ^ c - 1) ^^^ (M x₁ y₁ &&& (2 ^ c - 1))) &&&
           ((2 ^ c - 1) ^^^ (M x₁ y₂ &&& (2 ^ c - 1))) &&&
           ((2 ^ c - 1) ^^^ (M x₂ y₁ &&& (2 ^ c - 1))) &&&
           ((2 ^ c - 1) ^^^ (M x₂ y₂ &&& (2 ^ c - 1)))).testBit z.1 = true)).card := by
      unfold slotMult; congr 1; ext z
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, IsMonoRect, layer, coloringOfMasks,
        Nat.testBit_and, Nat.testBit_xor, testBit_full z.2, Bool.and_true, Bool.and_eq_true,
        Bool.true_xor, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨_, _, h12, h21, h22⟩, h11⟩
        exact ⟨⟨⟨h11, by rw [h12, h11]⟩, by rw [h21, h11]⟩, by rw [h22, h11]⟩
      · rintro ⟨⟨⟨h11, h12⟩, h21⟩, h22⟩
        exact ⟨⟨hx, hy, by rw [h12, h11], by rw [h21, h11], by rw [h22, h11]⟩, h11⟩
    rw [ht, hf]
  have hord : ∀ {n : ℕ} (g : Fin n × Fin n → ℕ),
      ∑ p ∈ orderedPairs n, g p = ∑ i : Fin n, ∑ j : Fin n, if i < j then g (i, j) else 0 := by
    intro n g
    unfold orderedPairs
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hord]
  refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
  split_ifs with hx
  · rw [hord]
    refine Finset.sum_congr rfl (fun y₁ _ => Finset.sum_congr rfl (fun y₂ _ => ?_))
    split_ifs with hy
    · exact hslot_eq x₁ x₂ y₁ y₂ hx hy
    · rfl
  · rfl

def grid17x17x17Masks (x : Fin 17) (y : Fin 17) : ℕ :=
  match x.1 with
  | 0 => match y.1 with | 0 => 130816 | 1 => 87466 | 2 => 39270 | 3 => 49980 | 4 => 92566 | 5 => 4080 | 6 => 42330 | 7 => 78796 | 8 => 65791 | 9 => 109141 | 10 => 26265 | 11 => 15555 | 12 => 104041 | 13 => 61455 | 14 => 23205 | 15 => 117811 | _ => 22873
  | 1 => match y.1 with | 0 => 109141 | 1 => 130816 | 2 => 49980 | 3 => 26265 | 4 => 4080 | 5 => 104041 | 6 => 78796 | 7 => 23205 | 8 => 87466 | 9 => 65791 | 10 => 15555 | 11 => 39270 | 12 => 61455 | 13 => 92566 | 14 => 117811 | 15 => 42330 | _ => 42662
  | 2 => match y.1 with | 0 => 26265 | 1 => 15555 | 2 => 130816 | 3 => 87466 | 4 => 42330 | 5 => 117811 | 6 => 104041 | 7 => 4080 | 8 => 39270 | 9 => 49980 | 10 => 65791 | 11 => 109141 | 12 => 23205 | 13 => 78796 | 14 => 92566 | 15 => 61455 | _ => 22102
  | 3 => match y.1 with | 0 => 15555 | 1 => 39270 | 2 => 109141 | 3 => 130816 | 4 => 117811 | 5 => 23205 | 6 => 4080 | 7 => 92566 | 8 => 49980 | 9 => 26265 | 10 => 87466 | 11 => 65791 | 12 => 78796 | 13 => 42330 | 14 => 61455 | 15 => 104041 | _ => 43433
  | 4 => match y.1 with | 0 => 104041 | 1 => 61455 | 2 => 23205 | 3 => 78796 | 4 => 130816 | 5 => 87466 | 6 => 39270 | 7 => 15555 | 8 => 92566 | 9 => 4080 | 10 => 42330 | 11 => 117811 | 12 => 65791 | 13 => 109141 | 14 => 26265 | 15 => 49980 | _ => 103829
  | 5 => match y.1 with | 0 => 61455 | 1 => 92566 | 2 => 78796 | 3 => 42330 | 4 => 109141 | 5 => 130816 | 6 => 15555 | 7 => 26265 | 8 => 4080 | 9 => 104041 | 10 => 117811 | 11 => 23205 | 12 => 87466 | 13 => 65791 | 14 => 49980 | 15 => 39270 | _ => 92778
  | 6 => match y.1 with | 0 => 23205 | 1 => 117811 | 2 => 92566 | 3 => 61455 | 4 => 26265 | 5 => 49980 | 6 => 130816 | 7 => 87466 | 8 => 42330 | 9 => 78796 | 10 => 104041 | 11 => 4080 | 12 => 39270 | 13 => 15555 | 14 => 65791 | 15 => 109141 | _ => 91493
  | 7 => match y.1 with | 0 => 117811 | 1 => 42330 | 2 => 61455 | 3 => 104041 | 4 => 49980 | 5 => 39270 | 6 => 109141 | 7 => 130816 | 8 => 78796 | 9 => 23205 | 10 => 4080 | 11 => 92566 | 12 => 15555 | 13 => 26265 | 14 => 87466 | 15 => 65791 | _ => 105114
  | 8 => match y.1 with | 0 => 65791 | 1 => 109141 | 2 => 26265 | 3 => 15555 | 4 => 104041 | 5 => 61455 | 6 => 23205 | 7 => 117811 | 8 => 130816 | 9 => 87466 | 10 => 39270 | 11 => 49980 | 12 => 92566 | 13 => 4080 | 14 => 42330 | 15 => 78796 | _ => 22873
  | 9 => match y.1 with | 0 => 87466 | 1 => 65791 | 2 => 15555 | 3 => 39270 | 4 => 61455 | 5 => 92566 | 6 => 117811 | 7 => 42330 | 8 => 109141 | 9 => 130816 | 10 => 49980 | 11 => 26265 | 12 => 4080 | 13 => 104041 | 14 => 78796 | 15 => 23205 | _ => 42662
  | 10 => match y.1 with | 0 => 39270 | 1 => 49980 | 2 => 65791 | 3 => 109141 | 4 => 23205 | 5 => 78796 | 6 => 92566 | 7 => 61455 | 8 => 26265 | 9 => 15555 | 10 => 130816 | 11 => 87466 | 12 => 42330 | 13 => 117811 | 14 => 104041 | 15 => 4080 | _ => 22102
  | 11 => match y.1 with | 0 => 49980 | 1 => 26265 | 2 => 87466 | 3 => 65791 | 4 => 78796 | 5 => 42330 | 6 => 61455 | 7 => 104041 | 8 => 15555 | 9 => 39270 | 10 => 109141 | 11 => 130816 | 12 => 117811 | 13 => 23205 | 14 => 4080 | 15 => 92566 | _ => 43433
  | 12 => match y.1 with | 0 => 92566 | 1 => 4080 | 2 => 42330 | 3 => 117811 | 4 => 65791 | 5 => 109141 | 6 => 26265 | 7 => 49980 | 8 => 104041 | 9 => 61455 | 10 => 23205 | 11 => 78796 | 12 => 130816 | 13 => 87466 | 14 => 39270 | 15 => 15555 | _ => 103829
  | 13 => match y.1 with | 0 => 4080 | 1 => 104041 | 2 => 117811 | 3 => 23205 | 4 => 87466 | 5 => 65791 | 6 => 49980 | 7 => 39270 | 8 => 61455 | 9 => 92566 | 10 => 78796 | 11 => 42330 | 12 => 109141 | 13 => 130816 | 14 => 15555 | 15 => 26265 | _ => 92778
  | 14 => match y.1 with | 0 => 42330 | 1 => 78796 | 2 => 104041 | 3 => 4080 | 4 => 39270 | 5 => 15555 | 6 => 65791 | 7 => 109141 | 8 => 23205 | 9 => 117811 | 10 => 92566 | 11 => 61455 | 12 => 26265 | 13 => 49980 | 14 => 130816 | 15 => 87466 | _ => 91493
  | 15 => match y.1 with | 0 => 78796 | 1 => 23205 | 2 => 4080 | 3 => 92566 | 4 => 15555 | 5 => 26265 | 6 => 87466 | 7 => 65791 | 8 => 117811 | 9 => 42330 | 10 => 61455 | 11 => 104041 | 12 => 49980 | 13 => 39270 | 14 => 109141 | 15 => 130816 | _ => 105114
  | _ => match y.1 with | 0 => 112824 | 1 => 29812 | 2 => 123618 | 3 => 53713 | 4 => 35723 | 5 => 83783 | 6 => 11822 | 7 => 72989 | 8 => 112824 | 9 => 29812 | 10 => 123618 | 11 => 53713 | 12 => 35723 | 13 => 83783 | 14 => 11822 | 15 => 72989 | _ => 52428

private lemma grid17_row0  : boxCountRow 17 17 17 grid17x17x17Masks 0  = 20 := by decide
private lemma grid17_row1  : boxCountRow 17 17 17 grid17x17x17Masks 1  = 18 := by decide
private lemma grid17_row2  : boxCountRow 17 17 17 grid17x17x17Masks 2  = 16 := by decide
private lemma grid17_row3  : boxCountRow 17 17 17 grid17x17x17Masks 3  = 16 := by decide
private lemma grid17_row4  : boxCountRow 17 17 17 grid17x17x17Masks 4  = 16 := by decide
private lemma grid17_row5  : boxCountRow 17 17 17 grid17x17x17Masks 5  = 16 := by decide
private lemma grid17_row6  : boxCountRow 17 17 17 grid17x17x17Masks 6  = 12 := by decide
private lemma grid17_row7  : boxCountRow 17 17 17 grid17x17x17Masks 7  = 12 := by decide
private lemma grid17_row8  : boxCountRow 17 17 17 grid17x17x17Masks 8  = 16 := by decide
private lemma grid17_row9  : boxCountRow 17 17 17 grid17x17x17Masks 9  = 14 := by decide
private lemma grid17_row10 : boxCountRow 17 17 17 grid17x17x17Masks 10 = 12 := by decide
private lemma grid17_row11 : boxCountRow 17 17 17 grid17x17x17Masks 11 = 12 := by decide
private lemma grid17_row12 : boxCountRow 17 17 17 grid17x17x17Masks 12 = 12 := by decide
private lemma grid17_row13 : boxCountRow 17 17 17 grid17x17x17Masks 13 = 12 := by decide
private lemma grid17_row14 : boxCountRow 17 17 17 grid17x17x17Masks 14 = 8  := by decide
private lemma grid17_row15 : boxCountRow 17 17 17 grid17x17x17Masks 15 = 8  := by decide
private lemma grid17_row16 : boxCountRow 17 17 17 grid17x17x17Masks 16 = 0  := by decide

private lemma sum_fin_17 (g : Fin 17 → ℕ) :
    (∑ i : Fin 17, g i) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 +
      g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 +
    (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + (g 14 + (g 15 + g 16))))))))))))))) = _
  omega

/-- Kernel-verified exact box count of our `[17]³` coloring extending `cube16Coloring`. -/
theorem grid17x17x17_boxCount_eq_220 :
    boxCount (coloringOfMasks (c := 17) grid17x17x17Masks) = 220 := by
  rw [boxCount_coloringOfMasks, sum_fin_17,
      grid17_row0, grid17_row1, grid17_row2, grid17_row3, grid17_row4, grid17_row5,
      grid17_row6, grid17_row7, grid17_row8, grid17_row9, grid17_row10, grid17_row11,
      grid17_row12, grid17_row13, grid17_row14, grid17_row15, grid17_row16]

/-- Kernel-verified frozen-core identity: restricting `grid17x17x17Masks` to `[16]³`
recovers `cube16Coloring` identically at every cell. -/
theorem grid17x17x17_extends_cube16 (x y z : Fin 16) :
    coloringOfMasks (c := 17) grid17x17x17Masks ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ ⟨z.1, by omega⟩ =
      cube16Coloring x y z := by
  revert x y z
  decide

/-- Kernel-verified upper bound `m(17) ≤ 220`. -/
theorem mCube_17_le_220 : mCube 17 ≤ 220 :=
  le_trans (mCube_le _) (le_of_eq grid17x17x17_boxCount_eq_220)

end BoxFree
