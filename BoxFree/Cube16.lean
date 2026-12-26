import BoxFree.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel

/-!
# Box-Free Coloring of `[16]³` via `𝔽₈ × 𝔽₂` Reciprocal Trace

We construct an explicit closed-form 2-coloring of `[16]³` using the finite field
`𝔽₈ ≅ 𝔽₂[t]/(t³ + t + 1)` extended by a parity bit `𝔽₂`:
  `f((x, s_x), (y, s_y), (z, s_z)) = Tr_{𝔽₈/𝔽₂}((x + y)⁻¹ (x + z)) ⊕ s_x ⊕ s_y ⊕ s_z`,
with the convention `0⁻¹ := 0`.

We formalize the complete algebraic field-theory proof that `f` contains no
monochromatic axis-parallel box, establishing `m(16) = 0` and hence
`m(11) = m(12) = m(13) = m(14) = m(15) = m(16) = 0`, substantially strengthening
the earlier `[11]³` refutation of `m(11) = 8` by Genkin (2026, v1) and narrowing
the largest box-free cube to `16 ≤ n* ≤ 20`.

We also include the Paley `(11, 5, 2)` biplane coloring of `[11]³`.
-/

namespace BoxFree

/-! ### Finite field `𝔽₈ = 𝔽₂[t]/(t³ + t + 1)` on `Fin 8` -/

/-- Addition in `𝔽₈` (bitwise XOR on 3-bit polynomials). -/
def gf8Add (u v : Fin 8) : Fin 8 :=
  ⟨u.1 ^^^ v.1, Nat.xor_lt_two_pow (n := 3) u.2 v.2⟩

/-- One step of multiplication by `t` modulo `t³ + t + 1` (`0b1011`). -/
def gf8MulT (u : Fin 8) : Fin 8 :=
  match u.1 with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 3
  | 5 => 1
  | 6 => 7
  | _ => 5

/-- Multiplication in `𝔽₈ = 𝔽₂[t]/(t³ + t + 1)`. -/
def gf8Mul (u v : Fin 8) : Fin 8 :=
  let a0 : Fin 8 := if v.1 &&& 1 ≠ 0 then u else 0
  let u1 := gf8MulT u
  let a1 : Fin 8 := if v.1 &&& 2 ≠ 0 then u1 else 0
  let u2 := gf8MulT u1
  let a2 : Fin 8 := if v.1 &&& 4 ≠ 0 then u2 else 0
  gf8Add (gf8Add a0 a1) a2

/-- Multiplicative inverse in `𝔽₈`, with `0⁻¹ := 0`. -/
def gf8Inv (u : Fin 8) : Fin 8 :=
  match u.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 2
  | 6 => 3
  | _ => 4

/-- Absolute trace `Tr_{𝔽₈/𝔽₂}(u) = u + u² + u⁴` (in basis `{1, t, t²}` this is bit 0). -/
def gf8Tr (u : Fin 8) : Bool :=
  decide (u.1 % 2 = 1)

lemma gf8Tr_eq_frob_sum (u : Fin 8) :
    gf8Tr u = decide (gf8Add (gf8Add u (gf8Mul u u)) (gf8Mul (gf8Mul u u) (gf8Mul u u)) = 1) := by
  revert u; decide

lemma gf8Add_comm (u v : Fin 8) : gf8Add u v = gf8Add v u := by revert u v; decide
lemma gf8Add_assoc (u v w : Fin 8) : gf8Add (gf8Add u v) w = gf8Add u (gf8Add v w) := by
  revert u v w; decide
lemma gf8Add_self (u : Fin 8) : gf8Add u u = 0 := by revert u; decide
lemma gf8Add_zero (u : Fin 8) : gf8Add u 0 = u := by revert u; decide
lemma gf8Mul_comm (u v : Fin 8) : gf8Mul u v = gf8Mul v u := by revert u v; decide
lemma gf8Mul_assoc (u v w : Fin 8) : gf8Mul (gf8Mul u v) w = gf8Mul u (gf8Mul v w) := by
  revert u v w; decide
lemma gf8Mul_add (u v w : Fin 8) :
    gf8Mul u (gf8Add v w) = gf8Add (gf8Mul u v) (gf8Mul u w) := by
  revert u v w; decide
lemma gf8Mul_inv_cancel (u : Fin 8) (hu : u ≠ 0) : gf8Mul u (gf8Inv u) = 1 := by
  revert u hu; decide
lemma gf8Inv_mul (u v : Fin 8) : gf8Inv (gf8Mul u v) = gf8Mul (gf8Inv u) (gf8Inv v) := by
  revert u v; decide
lemma gf8Inv_inv (u : Fin 8) : gf8Inv (gf8Inv u) = u := by revert u; decide
lemma gf8Mul_one (u : Fin 8) : gf8Mul u 1 = u := by revert u; decide
lemma gf8Tr_add (u v : Fin 8) : gf8Tr (gf8Add u v) = (gf8Tr u ^^ gf8Tr v) := by
  revert u v; decide
lemma gf8Mul_ne_zero (u v : Fin 8) (hu : u ≠ 0) (hv : v ≠ 0) : gf8Mul u v ≠ 0 := by
  revert u v hu hv; decide
lemma gf8Inv_ne_zero (u : Fin 8) (hu : u ≠ 0) : gf8Inv u ≠ 0 := by revert u hu; decide

/-- Key Field Identity 1: For every `ε : Bool`, the 4-element level set
`S_ε = {w ∈ 𝔽₈ | Tr(w⁻¹) = ε}` contains no affine 2-plane `{w, w+a, w+b, w+a+b}`
(because `∑_{w ∈ S_ε} w = 1 ≠ 0`, whereas every affine 2-plane sums to `0`). -/
lemma gf8_no_affine_plane_in_inv_trace_fiber (w a b : Fin 8)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ¬ (gf8Tr (gf8Inv w) = gf8Tr (gf8Inv (gf8Add w a)) ∧
       gf8Tr (gf8Inv w) = gf8Tr (gf8Inv (gf8Add w b)) ∧
       gf8Tr (gf8Inv w) = gf8Tr (gf8Inv (gf8Add w (gf8Add a b)))) := by
  revert w a b ha hb hab; decide

/-- Key Field Identity 2: For every `t ∈ 𝔽₈`, `Tr(t⁻¹ + (t + 1)⁻¹) = 1`. -/
lemma gf8_trace_inv_plus_inv_add_one (t : Fin 8) :
    gf8Tr (gf8Add (gf8Inv t) (gf8Inv (gf8Add t 1))) = true := by
  revert t; decide

/-- Low 3 bits of `x : Fin 16` as an element of `𝔽₈`. -/
def lo8 (x : Fin 16) : Fin 8 := ⟨x.1 % 8, Nat.mod_lt _ (by omega)⟩

/-- High bit of `x : Fin 16` as an element of `𝔽₂`. -/
def hi2 (x : Fin 16) : Bool := decide (x.1 / 8 = 1)

private lemma hi2_ne_of_lt_of_lo8_eq {x y : Fin 16} (hlt : x < y) (hlo : lo8 x = lo8 y) :
    hi2 x ≠ hi2 y := by
  have hm : x.1 % 8 = y.1 % 8 := congrArg Fin.val hlo
  have h1 : x.1 < y.1 := hlt
  have hx : x.1 < 16 := x.2
  have hy : y.1 < 16 := y.2
  simp only [hi2, ne_eq, decide_eq_decide]
  omega

/-- Explicit closed-form 2-coloring of `[16]³` via `𝔽₈ × 𝔽₂`. -/
def cube16Coloring : Coloring3D 16 16 16 := fun x y z =>
  ((gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x) (lo8 y))) (gf8Add (lo8 x) (lo8 z))) ^^ hi2 x) ^^
    hi2 y) ^^ hi2 z

/-- Main Theorem 1: `[16]³` admits a box-free 2-coloring (`m(16) = 0`). -/
theorem cube16_isBoxFree : IsBoxFree cube16Coloring := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hbox
  rcases hbox with ⟨hx, hy, hz, h112, h121, h122, h211, h212, h221, h222⟩
  set dx := gf8Add (lo8 x₁) (lo8 x₂)
  set dy := gf8Add (lo8 y₁) (lo8 y₂)
  set dz := gf8Add (lo8 z₁) (lo8 z₂)
  -- Step 1: dx, dy, dz must all be nonzero (otherwise the parity bit flips the color).
  have hdx : dx ≠ 0 := by
    intro h0
    have hux : lo8 x₁ = lo8 x₂ := by
      have h1 : gf8Add (lo8 x₁) dx = lo8 x₂ := by
        dsimp only [dx]; rw [← gf8Add_assoc, gf8Add_self, gf8Add_comm, gf8Add_zero]
      rw [h0, gf8Add_zero] at h1; exact h1
    have hsx : hi2 x₁ ≠ hi2 x₂ := hi2_ne_of_lt_of_lo8_eq hx hux
    have hval := h211
    dsimp only [cube16Coloring] at hval
    rw [← hux] at hval
    have : hi2 x₂ = hi2 x₁ := by
      revert hval
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₁) (lo8 y₁))) (gf8Add (lo8 x₁) (lo8 z₁))) <;>
      cases hi2 x₁ <;> cases hi2 x₂ <;> cases hi2 y₁ <;> cases hi2 z₁ <;> decide
    exact hsx this.symm
  have hdy : dy ≠ 0 := by
    intro h0
    have huy : lo8 y₁ = lo8 y₂ := by
      have h1 : gf8Add (lo8 y₁) dy = lo8 y₂ := by
        dsimp only [dy]; rw [← gf8Add_assoc, gf8Add_self, gf8Add_comm, gf8Add_zero]
      rw [h0, gf8Add_zero] at h1; exact h1
    have hsy : hi2 y₁ ≠ hi2 y₂ := hi2_ne_of_lt_of_lo8_eq hy huy
    have hval := h121
    dsimp only [cube16Coloring] at hval
    rw [← huy] at hval
    have : hi2 y₂ = hi2 y₁ := by
      revert hval
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₁) (lo8 y₁))) (gf8Add (lo8 x₁) (lo8 z₁))) <;>
      cases hi2 x₁ <;> cases hi2 y₁ <;> cases hi2 y₂ <;> cases hi2 z₁ <;> decide
    exact hsy this.symm
  have hdz : dz ≠ 0 := by
    intro h0
    have huz : lo8 z₁ = lo8 z₂ := by
      have h1 : gf8Add (lo8 z₁) dz = lo8 z₂ := by
        dsimp only [dz]; rw [← gf8Add_assoc, gf8Add_self, gf8Add_comm, gf8Add_zero]
      rw [h0, gf8Add_zero] at h1; exact h1
    have hsz : hi2 z₁ ≠ hi2 z₂ := hi2_ne_of_lt_of_lo8_eq hz huz
    have hval := h112
    dsimp only [cube16Coloring] at hval
    rw [← huz] at hval
    have : hi2 z₂ = hi2 z₁ := by
      revert hval
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₁) (lo8 y₁))) (gf8Add (lo8 x₁) (lo8 z₁))) <;>
      cases hi2 x₁ <;> cases hi2 y₁ <;> cases hi2 z₁ <;> cases hi2 z₂ <;> decide
    exact hsz this.symm
  have hux₂ : lo8 x₂ = gf8Add (lo8 x₁) dx := by
    dsimp only [dx]; rw [← gf8Add_assoc, gf8Add_self, gf8Add_comm, gf8Add_zero]
  have huy₂ : lo8 y₂ = gf8Add (lo8 y₁) dy := by
    dsimp only [dy]; rw [← gf8Add_assoc, gf8Add_self, gf8Add_comm, gf8Add_zero]
  have huz₂ : lo8 z₂ = gf8Add (lo8 z₁) dz := by
    dsimp only [dz]; rw [← gf8Add_assoc, gf8Add_self, gf8Add_comm, gf8Add_zero]
  -- Step 2: Case split on `dx = dy` vs `dx ≠ dy`.
  by_cases hdxdy : dx = dy
  · -- Case `dx = dy`: combine the two x-edge equations at `z = z₁`.
    have hx_e1 : (gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₂) (lo8 y₁))) (gf8Add (lo8 x₂) (lo8 z₁))) ^^
                  gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₁) (lo8 y₁))) (gf8Add (lo8 x₁) (lo8 z₁)))) =
                 (hi2 x₂ ^^ hi2 x₁) := by
      have hv := h211
      dsimp only [cube16Coloring] at hv
      revert hv
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₂) (lo8 y₁))) (gf8Add (lo8 x₂) (lo8 z₁))) <;>
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₁) (lo8 y₁))) (gf8Add (lo8 x₁) (lo8 z₁))) <;>
      cases hi2 x₁ <;> cases hi2 x₂ <;> cases hi2 y₁ <;> cases hi2 z₁ <;> decide
    have hx_e2 : (gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₂) (lo8 y₂))) (gf8Add (lo8 x₂) (lo8 z₁))) ^^
                  gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₁) (lo8 y₂))) (gf8Add (lo8 x₁) (lo8 z₁)))) =
                 (hi2 x₂ ^^ hi2 x₁) := by
      have hv : cube16Coloring x₂ y₂ z₁ = cube16Coloring x₁ y₂ z₁ := h221.trans h121.symm
      dsimp only [cube16Coloring] at hv
      revert hv
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₂) (lo8 y₂))) (gf8Add (lo8 x₂) (lo8 z₁))) <;>
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x₁) (lo8 y₂))) (gf8Add (lo8 x₁) (lo8 z₁))) <;>
      cases hi2 x₁ <;> cases hi2 x₂ <;> cases hi2 y₂ <;> cases hi2 z₁ <;> decide
    set u := gf8Add (lo8 x₁) (lo8 y₁)
    have hsum1 : gf8Add (lo8 x₂) (lo8 y₁) = gf8Add u dx := by
      rw [hux₂]; dsimp only [u]; rw [gf8Add_assoc, gf8Add_comm dx (lo8 y₁), ← gf8Add_assoc]
    have hsum2 : gf8Add (lo8 x₁) (lo8 y₂) = gf8Add u dx := by
      rw [huy₂, ← hdxdy]; dsimp only [u]; rw [← gf8Add_assoc]
    have hsum3 : gf8Add (lo8 x₂) (lo8 y₂) = u := by
      rw [hux₂, huy₂, ← hdxdy]; dsimp only [u]
      rw [gf8Add_assoc, ← gf8Add_assoc dx (lo8 y₁) dx, gf8Add_comm dx (lo8 y₁), gf8Add_assoc,
          gf8Add_self, gf8Add_zero]
    have hsumz : gf8Add (lo8 x₂) (lo8 z₁) = gf8Add (gf8Add (lo8 x₁) (lo8 z₁)) dx := by
      rw [hux₂, gf8Add_assoc, gf8Add_comm dx (lo8 z₁), ← gf8Add_assoc]
    rw [hsum1, hsumz] at hx_e1
    rw [hsum3, hsum2, hsumz] at hx_e2
    have hcomb : gf8Tr (gf8Mul (gf8Add (gf8Inv u) (gf8Inv (gf8Add u dx))) dx) = false := by
      have h1 := hx_e1.trans hx_e2.symm
      generalize gf8Add (lo8 x₁) (lo8 z₁) = z0 at h1
      rw [gf8Mul_add (gf8Inv (gf8Add u dx)) z0 dx, gf8Tr_add,
          gf8Mul_add (gf8Inv u) z0 dx, gf8Tr_add] at h1
      rw [gf8Mul_comm, gf8Mul_add, gf8Tr_add,
          gf8Mul_comm dx (gf8Inv u), gf8Mul_comm dx (gf8Inv (gf8Add u dx))]
      have hcancel : ∀ A B C D : Bool, ((A ^^ B) ^^ C) = ((C ^^ D) ^^ A) → (D ^^ B) = false := by
        decide
      exact hcancel _ _ _ _ h1
    set t := gf8Mul u (gf8Inv dx)
    have hsub : gf8Mul (gf8Add (gf8Inv u) (gf8Inv (gf8Add u dx))) dx =
                gf8Add (gf8Inv t) (gf8Inv (gf8Add t 1)) := by
      have hinv1 : gf8Mul (gf8Inv u) dx = gf8Inv t := by
        dsimp only [t]; rw [gf8Inv_mul, gf8Inv_inv]
      have hinv2 : gf8Mul (gf8Inv (gf8Add u dx)) dx = gf8Inv (gf8Add t 1) := by
        have ht1 : gf8Add t 1 = gf8Mul (gf8Add u dx) (gf8Inv dx) := by
          dsimp only [t]
          rw [gf8Mul_comm (gf8Add u dx), gf8Mul_add, gf8Mul_comm (gf8Inv dx) u,
              gf8Mul_comm (gf8Inv dx) dx, gf8Mul_inv_cancel dx hdx]
        rw [ht1, gf8Inv_mul, gf8Inv_inv]
      rw [gf8Mul_comm, gf8Mul_add, gf8Mul_comm dx (gf8Inv u),
          gf8Mul_comm dx (gf8Inv (gf8Add u dx)), hinv1, hinv2]
    rw [hsub, gf8_trace_inv_plus_inv_add_one t] at hcomb
    cases hcomb
  · -- Case `dx ≠ dy`: all 4 z-edges put {u, u+dx, u+dy, u+dx+dy} in the same Tr(dz * ·⁻¹) fiber!
    have z_edge : ∀ (x y : Fin 16),
        cube16Coloring x y z₂ = cube16Coloring x y z₁ →
        gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x) (lo8 y))) dz) = (hi2 z₂ ^^ hi2 z₁) := by
      intro x y heq
      dsimp only [cube16Coloring] at heq
      have hz2 : gf8Add (lo8 x) (lo8 z₂) = gf8Add (gf8Add (lo8 x) (lo8 z₁)) dz := by
        rw [huz₂, gf8Add_assoc]
      rw [hz2, gf8Mul_add, gf8Tr_add] at heq
      revert heq
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x) (lo8 y))) (gf8Add (lo8 x) (lo8 z₁))) <;>
      cases gf8Tr (gf8Mul (gf8Inv (gf8Add (lo8 x) (lo8 y))) dz) <;>
      cases hi2 x <;> cases hi2 y <;> cases hi2 z₁ <;> cases hi2 z₂ <;> decide
    have e11 := z_edge x₁ y₁ h112
    have e12 := z_edge x₁ y₂ (h122.trans h121.symm)
    have e21 := z_edge x₂ y₁ (h212.trans h211.symm)
    have e22 := z_edge x₂ y₂ (h222.trans h221.symm)
    set u := gf8Add (lo8 x₁) (lo8 y₁)
    set w := gf8Mul u (gf8Inv dz)
    set a := gf8Mul dx (gf8Inv dz)
    set b := gf8Mul dy (gf8Inv dz)
    have hinv_dz : gf8Inv dz ≠ 0 := gf8Inv_ne_zero dz hdz
    have ha : a ≠ 0 := gf8Mul_ne_zero dx (gf8Inv dz) hdx hinv_dz
    have hb : b ≠ 0 := gf8Mul_ne_zero dy (gf8Inv dz) hdy hinv_dz
    have hab : a ≠ b := by
      intro heq
      have h1 : gf8Mul a dz = gf8Mul b dz := congrArg (fun q => gf8Mul q dz) heq
      dsimp only [a, b] at h1
      rw [gf8Mul_assoc, gf8Mul_assoc, gf8Mul_comm (gf8Inv dz) dz,
          gf8Mul_inv_cancel dz hdz, gf8Mul_one, gf8Mul_one] at h1
      exact hdxdy h1
    have rescale : ∀ v : Fin 8, gf8Mul (gf8Inv v) dz = gf8Inv (gf8Mul v (gf8Inv dz)) := by
      intro v; rw [gf8Inv_mul, gf8Inv_inv]
    have s21 : gf8Add (lo8 x₂) (lo8 y₁) = gf8Add u dx := by
      rw [hux₂]; dsimp only [u]; rw [gf8Add_assoc, gf8Add_comm dx (lo8 y₁), ← gf8Add_assoc]
    have s12 : gf8Add (lo8 x₁) (lo8 y₂) = gf8Add u dy := by
      rw [huy₂]; dsimp only [u]; rw [← gf8Add_assoc]
    have s22 : gf8Add (lo8 x₂) (lo8 y₂) = gf8Add u (gf8Add dx dy) := by
      rw [hux₂, huy₂]; dsimp only [u]
      rw [gf8Add_assoc, ← gf8Add_assoc dx (lo8 y₁) dy, gf8Add_comm dx (lo8 y₁),
          gf8Add_assoc, ← gf8Add_assoc]
    have f11 : gf8Tr (gf8Inv w) = (hi2 z₂ ^^ hi2 z₁) := by
      dsimp only [w]; rw [← rescale]; exact e11
    have f21 : gf8Tr (gf8Inv (gf8Add w a)) = (hi2 z₂ ^^ hi2 z₁) := by
      have hw : gf8Add w a = gf8Mul (gf8Add u dx) (gf8Inv dz) := by
        dsimp only [w, a]; rw [gf8Mul_comm (gf8Add u dx), gf8Mul_add,
          gf8Mul_comm (gf8Inv dz), gf8Mul_comm (gf8Inv dz)]
      rw [hw, ← rescale, ← s21]; exact e21
    have f12 : gf8Tr (gf8Inv (gf8Add w b)) = (hi2 z₂ ^^ hi2 z₁) := by
      have hw : gf8Add w b = gf8Mul (gf8Add u dy) (gf8Inv dz) := by
        dsimp only [w, b]; rw [gf8Mul_comm (gf8Add u dy), gf8Mul_add,
          gf8Mul_comm (gf8Inv dz), gf8Mul_comm (gf8Inv dz)]
      rw [hw, ← rescale, ← s12]; exact e12
    have f22 : gf8Tr (gf8Inv (gf8Add w (gf8Add a b))) = (hi2 z₂ ^^ hi2 z₁) := by
      have hw : gf8Add w (gf8Add a b) = gf8Mul (gf8Add u (gf8Add dx dy)) (gf8Inv dz) := by
        have h1 : gf8Add a b = gf8Mul (gf8Add dx dy) (gf8Inv dz) := by
          dsimp only [a, b]; rw [gf8Mul_comm (gf8Add dx dy), gf8Mul_add,
            gf8Mul_comm (gf8Inv dz), gf8Mul_comm (gf8Inv dz)]
        rw [h1]; dsimp only [w]
        rw [gf8Mul_comm (gf8Add u _), gf8Mul_add,
            gf8Mul_comm (gf8Inv dz), gf8Mul_comm (gf8Inv dz)]
      rw [hw, ← rescale, ← s22]; exact e22
    exact gf8_no_affine_plane_in_inv_trace_fiber w a b ha hb hab
      ⟨f11.trans f21.symm, f11.trans f12.symm, f11.trans f22.symm⟩

/-- Every cube `[n]³` with `n ≤ 16` admits a box-free 2-coloring (`m(n) = 0`),
strengthening the earlier `[11]³` refutation of `m(11) = 8` (Genkin 2026, v1) for
Alm & Miller (2026, §7.3 and Problem 1). -/
theorem mCube_eq_zero_of_le_16 (n : ℕ) (hn : n ≤ 16) : mCube n = 0 :=
  mCube_eq_zero_of_isBoxFree _ (IsBoxFree.subgrid cube16Coloring cube16_isBoxFree hn hn hn)

/-- Explicit Corollary: `m(11) = 0` and `m(16) = 0`. -/
theorem mCube_11_eq_zero : mCube 11 = 0 := mCube_eq_zero_of_le_16 11 (by omega)
theorem mCube_16_eq_zero : mCube 16 = 0 := mCube_eq_zero_of_le_16 16 (by omega)

/-- Subgrid corollary: `N(a, b) ≥ 16` for all `a, b ≤ 16`. -/
theorem exists_isBoxFree_of_le_16 {a b : ℕ} (ha : a ≤ 16) (hb : b ≤ 16) :
    ∃ f : Coloring3D a b 16, IsBoxFree f :=
  ⟨_, IsBoxFree.subgrid cube16Coloring cube16_isBoxFree ha hb le_rfl⟩

/-- `cube16Coloring` is perfectly balanced: exactly `2048` of its `4096` cells are `true`. -/
theorem cube16_ones_eq :
    (Finset.univ.filter (fun p : Fin 16 × Fin 16 × Fin 16 =>
      cube16Coloring p.1 p.2.1 p.2.2 = true)).card = 2048 := by
  have hcol : ∀ x y : Fin 16,
      (Finset.univ.filter (fun z : Fin 16 => cube16Coloring x y z = true)).card = 8 := by
    intro x y
    let S1 := Finset.univ.filter (fun z : Fin 16 => cube16Coloring x y z = true)
    let S0 := Finset.univ.filter (fun z : Fin 16 => cube16Coloring x y z = false)
    have htot : S1.card + S0.card = 16 := by
      rw [← Finset.card_union_of_disjoint]
      · have : S1 ∪ S0 = Finset.univ := by
          ext z; simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases cube16Coloring x y z <;> simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro z _ h1 h2; rw [h1] at h2; cases h2
    have hflip : ∀ z : Fin 16,
        cube16Coloring x y ⟨z.1 ^^^ 8, Nat.xor_lt_two_pow (n := 4) z.2 (by decide)⟩ =
          !(cube16Coloring x y z) := by
      revert x y; decide
    have hbij : S1.card = S0.card := by
      refine Finset.card_bij
        (fun z _ => ⟨z.1 ^^^ 8, Nat.xor_lt_two_pow (n := 4) z.2 (by decide)⟩) ?_ ?_ ?_
      · intro z hz
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hflip z, hz]; rfl
      · intro z₁ _ z₂ _ heq
        have hv : z₁.1 ^^^ 8 = z₂.1 ^^^ 8 := congrArg Fin.val heq
        have h1 : (z₁.1 ^^^ 8) ^^^ 8 = (z₂.1 ^^^ 8) ^^^ 8 := congrArg (· ^^^ 8) hv
        simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
        exact Fin.ext h1
      · intro z hz
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        refine ⟨⟨z.1 ^^^ 8, Nat.xor_lt_two_pow (n := 4) z.2 (by decide)⟩, ?_, ?_⟩
        · rw [hflip z, hz]; rfl
        · apply Fin.ext
          simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    change S1.card = 8; omega
  have hsum : (Finset.univ.filter (fun p : Fin 16 × Fin 16 × Fin 16 =>
      cube16Coloring p.1 p.2.1 p.2.2 = true)).card =
      ∑ x : Fin 16, ∑ y : Fin 16,
        (Finset.univ.filter (fun z : Fin 16 => cube16Coloring x y z = true)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  simp [hcol]

/-! ### Bonus: Paley `(11, 5, 2)` Biplane Coloring of `[11]³` -/

/-- Explicit Paley quadratic-residue coloring of `[11]³`:
`f(x, y, z) = 1` iff `(x + y + z) mod 11 ∈ {1, 3, 4, 5, 9}`. -/
def paley11Coloring : Coloring3D 11 11 11 := fun x y z =>
  let s := (x.1 + y.1 + z.1) % 11
  s == 1 || s == 3 || s == 4 || s == 5 || s == 9

private def isQR11 (r : Fin 11) : Bool :=
  r.1 == 1 || r.1 == 3 || r.1 == 4 || r.1 == 5 || r.1 == 9

private lemma paley11_no_mono_sumset (s a b c : Fin 11)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ (isQR11 (s + c) = isQR11 s ∧
       isQR11 (s + b) = isQR11 s ∧
       isQR11 (s + b + c) = isQR11 s ∧
       isQR11 (s + a) = isQR11 s ∧
       isQR11 (s + a + c) = isQR11 s ∧
       isQR11 (s + a + b) = isQR11 s ∧
       isQR11 (s + a + b + c) = isQR11 s) := by
  revert s a b c ha hb hc; decide

/-- Direct proof that `paley11Coloring` is box-free on `[11]³`. -/
theorem paley11_isBoxFree : IsBoxFree paley11Coloring := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hbox
  rcases hbox with ⟨hx, hy, hz, h112, h121, h122, h211, h212, h221, h222⟩
  let s : Fin 11 := x₁ + y₁ + z₁
  let a : Fin 11 := x₂ - x₁
  let b : Fin 11 := y₂ - y₁
  let c : Fin 11 := z₂ - z₁
  have ha : a ≠ 0 := by intro h; apply ne_of_lt hx; exact (sub_eq_zero.mp h).symm
  have hb : b ≠ 0 := by intro h; apply ne_of_lt hy; exact (sub_eq_zero.mp h).symm
  have hc : c ≠ 0 := by intro h; apply ne_of_lt hz; exact (sub_eq_zero.mp h).symm
  have hval : ∀ x y z : Fin 11, paley11Coloring x y z = isQR11 (x + y + z) := by
    intro x y z
    simp only [paley11Coloring, isQR11, Fin.val_add]
    have hm : ((x.1 + y.1) % 11 + z.1) % 11 = (x.1 + y.1 + z.1) % 11 := by omega
    rw [hm]
  simp only [hval] at h112 h121 h122 h211 h212 h221 h222
  have eq1 : x₁ + y₁ + z₂ = s + c := by dsimp [s, c]; abel
  have eq2 : x₁ + y₂ + z₁ = s + b := by dsimp [s, b]; abel
  have eq3 : x₁ + y₂ + z₂ = s + b + c := by dsimp [s, b, c]; abel
  have eq4 : x₂ + y₁ + z₁ = s + a := by dsimp [s, a]; abel
  have eq5 : x₂ + y₁ + z₂ = s + a + c := by dsimp [s, a, c]; abel
  have eq6 : x₂ + y₂ + z₁ = s + a + b := by dsimp [s, a, b]; abel
  have eq7 : x₂ + y₂ + z₂ = s + a + b + c := by dsimp [s, a, b, c]; abel
  rw [eq1] at h112; rw [eq2] at h121; rw [eq3] at h122
  rw [eq4] at h211; rw [eq5] at h212; rw [eq6] at h221; rw [eq7] at h222
  exact paley11_no_mono_sumset s a b c ha hb hc ⟨h112, h121, h122, h211, h212, h221, h222⟩

end BoxFree
