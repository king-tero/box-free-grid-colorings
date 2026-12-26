import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Lift

/-!
# Core Definitions for Box-Free 2-Colorings of Grids

This file defines 2-colorings of 2D and 3D finite grids, monochromatic rectangles
and axis-parallel boxes, the extremal parameters `ρ(a, b)` and `m(n)`, and the
fundamental layer-counting bounds (Alm & Miller, arXiv:2611.19635, Lemmas 4.1 & 7.6).
-/

namespace BoxFree

/-- A 2-coloring of the 2D grid `[a] × [b]`. -/
abbrev Coloring2D (a b : ℕ) := Fin a → Fin b → Bool

/-- A 2-coloring of the 3D grid `[a] × [b] × [c]`. -/
abbrev Coloring3D (a b c : ℕ) := Fin a → Fin b → Fin c → Bool

/-- A monochromatic axis-parallel rectangle in a 2D coloring. -/
def IsMonoRect {a b : ℕ} (f : Coloring2D a b)
    (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧
  f x₁ y₂ = f x₁ y₁ ∧ f x₂ y₁ = f x₁ y₁ ∧ f x₂ y₂ = f x₁ y₁

instance {a b : ℕ} (f : Coloring2D a b) (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) :
    Decidable (IsMonoRect f x₁ x₂ y₁ y₂) := by
  unfold IsMonoRect; infer_instance

/-- A monochromatic axis-parallel box in a 3D coloring. -/
def IsMonoBox {a b c : ℕ} (f : Coloring3D a b c)
    (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) (z₁ z₂ : Fin c) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ z₁ < z₂ ∧
  f x₁ y₁ z₂ = f x₁ y₁ z₁ ∧
  f x₁ y₂ z₁ = f x₁ y₁ z₁ ∧
  f x₁ y₂ z₂ = f x₁ y₁ z₁ ∧
  f x₂ y₁ z₁ = f x₁ y₁ z₁ ∧
  f x₂ y₁ z₂ = f x₁ y₁ z₁ ∧
  f x₂ y₂ z₁ = f x₁ y₁ z₁ ∧
  f x₂ y₂ z₂ = f x₁ y₁ z₁

instance {a b c : ℕ} (f : Coloring3D a b c)
    (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) (z₁ z₂ : Fin c) :
    Decidable (IsMonoBox f x₁ x₂ y₁ y₂ z₁ z₂) := by
  unfold IsMonoBox; infer_instance

/-- A 3D coloring is box-free if it contains no monochromatic axis-parallel box. -/
def IsBoxFree {a b c : ℕ} (f : Coloring3D a b c) : Prop :=
  ∀ x₁ x₂ y₁ y₂ z₁ z₂, ¬ IsMonoBox f x₁ x₂ y₁ y₂ z₁ z₂

/-- All ordered strictly increasing pairs in `Fin n`. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

lemma card_orderedPairs (n : ℕ) : (orderedPairs n).card = n.choose 2 := by
  have h1 : (orderedPairs n).card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1_mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
      have h2_mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩
        simp [orderedPairs, hlt]
      · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩
        simp [orderedPairs, hgt]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact count of monochromatic rectangles in a 2D coloring. -/
def rectCount {a b : ℕ} (f : Coloring2D a b) : ℕ :=
  ((orderedPairs a ×ˢ orderedPairs b).filter
    (fun q => IsMonoRect f q.1.1 q.1.2 q.2.1 q.2.2)).card

/-- Exact count of monochromatic boxes in a 3D coloring. -/
def boxCount {a b c : ℕ} (f : Coloring3D a b c) : ℕ :=
  (((orderedPairs a ×ˢ orderedPairs b) ×ˢ orderedPairs c).filter
    (fun q => IsMonoBox f q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)).card

/-- `f` is box-free iff `boxCount f = 0`. -/
lemma isBoxFree_iff_boxCount_eq_zero {a b c : ℕ} (f : Coloring3D a b c) :
    IsBoxFree f ↔ boxCount f = 0 := by
  simp only [IsBoxFree, boxCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_product, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.forall]
  constructor
  · intro h x₁ x₂ y₁ y₂ z₁ z₂ _
    exact h x₁ x₂ y₁ y₂ z₁ z₂
  · intro h x₁ x₂ y₁ y₂ z₁ z₂ hbox
    exact h x₁ x₂ y₁ y₂ z₁ z₂ ⟨⟨hbox.1, hbox.2.1⟩, hbox.2.2.1⟩ hbox

/-- Restriction of a box-free coloring to any smaller grid is box-free. -/
theorem IsBoxFree.subgrid {a b c a' b' c' : ℕ}
    (f : Coloring3D a b c) (hf : IsBoxFree f)
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    IsBoxFree (fun (x : Fin a') (y : Fin b') (z : Fin c') =>
      f ⟨x.1, lt_of_lt_of_le x.2 ha⟩ ⟨y.1, lt_of_lt_of_le y.2 hb⟩ ⟨z.1, lt_of_lt_of_le z.2 hc⟩) := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hbox
  exact hf ⟨x₁.1, lt_of_lt_of_le x₁.2 ha⟩ ⟨x₂.1, lt_of_lt_of_le x₂.2 ha⟩
           ⟨y₁.1, lt_of_lt_of_le y₁.2 hb⟩ ⟨y₂.1, lt_of_lt_of_le y₂.2 hb⟩
           ⟨z₁.1, lt_of_lt_of_le z₁.2 hc⟩ ⟨z₂.1, lt_of_lt_of_le z₂.2 hc⟩ hbox

/-- Minimum number of monochromatic rectangles in any 2-coloring of `[a] × [b]`. -/
noncomputable def rho (a b : ℕ) : ℕ :=
  sInf (Set.range (rectCount (a := a) (b := b)))

lemma rho_le {a b : ℕ} (f : Coloring2D a b) : rho a b ≤ rectCount f :=
  Nat.sInf_le ⟨f, rfl⟩

lemma le_rho {a b k : ℕ} (h : ∀ f : Coloring2D a b, k ≤ rectCount f) : k ≤ rho a b := by
  refine le_csInf ⟨rectCount (fun _ _ => false), ⟨fun _ _ => false, rfl⟩⟩ ?_
  rintro _ ⟨f, rfl⟩
  exact h f

lemma exists_coloring2D_rectCount_eq_rho (a b : ℕ) :
    ∃ f : Coloring2D a b, rectCount f = rho a b := by
  have hne : (Set.range (rectCount (a := a) (b := b))).Nonempty :=
    ⟨rectCount (fun _ _ => false), fun _ _ => false, rfl⟩
  exact Nat.sInf_mem hne

/-- Minimum number of monochromatic boxes in any 2-coloring of `[n]³`. -/
noncomputable def mCube (n : ℕ) : ℕ :=
  sInf (Set.range (boxCount (a := n) (b := n) (c := n)))

lemma mCube_le {n : ℕ} (f : Coloring3D n n n) : mCube n ≤ boxCount f :=
  Nat.sInf_le ⟨f, rfl⟩

lemma le_mCube {n k : ℕ} (h : ∀ f : Coloring3D n n n, k ≤ boxCount f) : k ≤ mCube n := by
  refine le_csInf ⟨boxCount (fun _ _ _ => false), ⟨fun _ _ _ => false, rfl⟩⟩ ?_
  rintro _ ⟨f, rfl⟩
  exact h f

lemma exists_coloring3D_boxCount_eq_mCube (n : ℕ) :
    ∃ f : Coloring3D n n n, boxCount f = mCube n := by
  have hne : (Set.range (boxCount (a := n) (b := n) (c := n))).Nonempty :=
    ⟨boxCount (fun _ _ _ => false), fun _ _ _ => false, rfl⟩
  exact Nat.sInf_mem hne

lemma mCube_eq_zero_of_isBoxFree {n : ℕ} (f : Coloring3D n n n) (hf : IsBoxFree f) :
    mCube n = 0 := by
  have h := mCube_le f
  rw [(isBoxFree_iff_boxCount_eq_zero f).mp hf] at h
  exact Nat.le_zero.mp h

/-- Layer `z` of a 3D coloring. -/
def layer {a b c : ℕ} (f : Coloring3D a b c) (z : Fin c) : Coloring2D a b :=
  fun x y => f x y z

/-- Number of layers in which a colored rectangle slot `(x₁,x₂,y₁,y₂,col)` appears. -/
def slotMult {a b c : ℕ} (f : Coloring3D a b c)
    (q : (Fin a × Fin a) × (Fin b × Fin b)) (col : Bool) : ℕ :=
  (Finset.univ.filter (fun z : Fin c =>
    IsMonoRect (layer f z) q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 z = col)).card

/-- Total monochromatic rectangles across all `c` layers equals the sum of slot multiplicities. -/
lemma sum_layer_rectCount_eq_sum_slotMult {a b c : ℕ} (f : Coloring3D a b c) :
    ∑ z : Fin c, rectCount (layer f z) =
    ∑ col : Bool, ∑ q ∈ orderedPairs a ×ˢ orderedPairs b, slotMult f q col := by
  have h_split : ∀ z : Fin c,
      rectCount (layer f z) =
      ∑ col : Bool, ((orderedPairs a ×ˢ orderedPairs b).filter
        (fun q => IsMonoRect (layer f z) q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 z = col)).card := by
    intro z
    unfold rectCount
    rw [Fintype.sum_bool, ← Finset.card_union_of_disjoint]
    · congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      cases f q.1.1 q.2.1 z <;> simp
    · rw [Finset.disjoint_filter]
      intro q _ h1 h2; rw [h1.2] at h2; cases h2.2
  simp_rw [h_split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun col _ => ?_)
  simp_rw [slotMult, Finset.card_filter]
  exact Finset.sum_comm

/-- Exact box count equals `∑ col, ∑ q, (slotMult f q col).choose 2`. -/
lemma boxCount_eq_sum_choose_slotMult {a b c : ℕ} (f : Coloring3D a b c) :
    boxCount f =
    ∑ col : Bool, ∑ q ∈ orderedPairs a ×ˢ orderedPairs b, (slotMult f q col).choose 2 := by
  unfold boxCount
  have h1 : ∀ q ∈ orderedPairs a ×ˢ orderedPairs b,
      ((orderedPairs c).filter (fun p =>
        IsMonoBox f q.1.1 q.1.2 q.2.1 q.2.2 p.1 p.2)).card =
      ∑ col : Bool, (slotMult f q col).choose 2 := by
    intro q hq
    simp only [Finset.mem_product, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hsplit : ((orderedPairs c).filter (fun p =>
        IsMonoBox f q.1.1 q.1.2 q.2.1 q.2.2 p.1 p.2)).card =
      ∑ col : Bool, ((orderedPairs c).filter (fun p =>
        IsMonoBox f q.1.1 q.1.2 q.2.1 q.2.2 p.1 p.2 ∧ f q.1.1 q.2.1 p.1 = col)).card := by
      rw [Fintype.sum_bool, ← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union]
        cases f q.1.1 q.2.1 p.1 <;> simp
      · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1.2] at h2; cases h2.2
    rw [hsplit]
    refine Finset.sum_congr rfl (fun col _ => ?_)
    let S : Finset (Fin c) := Finset.univ.filter (fun z : Fin c =>
      IsMonoRect (layer f z) q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 z = col)
    change _ = S.card.choose 2
    rw [← Finset.card_powersetCard 2 S]
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      rcases hp with ⟨hlt, hbox, hcol⟩
      refine ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [show z ∈ S ↔ (IsMonoRect (layer f z) q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 z = col)
        by simp [S]]
      rcases hbox with ⟨hx, hy, _, h1, h2, h3, h4, h5, h6, h7⟩
      rcases hz with rfl | rfl
      · exact ⟨⟨hx, hy, h2, h4, h6⟩, hcol⟩
      · exact ⟨⟨hx, hy, by dsimp [layer]; rw [h3, h1], by dsimp [layer]; rw [h5, h1], by dsimp [layer]; rw [h7, h1]⟩, by rw [h1, hcol]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin c)) := by rw [← heq]; simp
      have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin c)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
      have hu : IsMonoRect (layer f u) q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 u = col := by
        simpa [S] using hs.1 (by simp)
      have hv : IsMonoRect (layer f v) q.1.1 q.1.2 q.2.1 q.2.2 ∧ f q.1.1 q.2.1 v = col := by
        simpa [S] using hs.1 (by simp)
      dsimp only [IsMonoRect, layer] at hu hv
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨by simp [orderedPairs, hlt], ?_, hu.2⟩
        exact ⟨hq.1, hq.2, hlt, by rw [hv.2, hu.2], hu.1.2.2.1,
          by rw [hv.1.2.2.1, hv.2, hu.2], hu.1.2.2.2.1,
          by rw [hv.1.2.2.2.1, hv.2, hu.2], hu.1.2.2.2.2,
          by rw [hv.1.2.2.2.2, hv.2, hu.2]⟩
      · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩
        rw [Finset.mem_filter]
        refine ⟨by simp [orderedPairs, hgt], ?_, hv.2⟩
        exact ⟨hq.1, hq.2, hgt, by rw [hu.2, hv.2], hv.1.2.2.1,
          by rw [hu.1.2.2.1, hu.2, hv.2], hv.1.2.2.2.1,
          by rw [hu.1.2.2.2.1, hu.2, hv.2], hv.1.2.2.2.2,
          by rw [hu.1.2.2.2.2, hu.2, hv.2]⟩
  have hcard : (((orderedPairs a ×ˢ orderedPairs b) ×ˢ orderedPairs c).filter
      (fun r => IsMonoBox f r.1.1.1 r.1.1.2 r.1.2.1 r.1.2.2 r.2.1 r.2.2)).card =
      ∑ q ∈ orderedPairs a ×ˢ orderedPairs b,
        ((orderedPairs c).filter (fun p => IsMonoBox f q.1.1 q.1.2 q.2.1 q.2.2 p.1 p.2)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_product]
  rw [hcard, Finset.sum_congr rfl h1, Finset.sum_comm]

lemma le_choose_two_add_one (k : ℕ) : k ≤ k.choose 2 + 1 := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      have h : (r + 2).choose 2 = (r + 2) * (r + 1) / 2 := by
        rw [Nat.choose_two_right]; simp
      rw [h]
      have h2 : 2 * (r + 1) ≤ (r + 2) * (r + 1) :=
        Nat.mul_le_mul_right (r + 1) (by omega)
      omega

/-- Alm & Miller Lemma 7.6 (layer-counting lower bound on monochromatic boxes):
`c * ρ(a, b) ≤ boxCount f + 2 * C(a, 2) * C(b, 2)`. -/
theorem layer_box_bound {a b c : ℕ} (f : Coloring3D a b c) :
    c * rho a b ≤ boxCount f + 2 * a.choose 2 * b.choose 2 := by
  have h1 : c * rho a b ≤ ∑ z : Fin c, rectCount (layer f z) := by
    calc c * rho a b = ∑ _z : Fin c, rho a b := by simp
      _ ≤ ∑ z : Fin c, rectCount (layer f z) := Finset.sum_le_sum (fun z _ => rho_le _)
  rw [sum_layer_rectCount_eq_sum_slotMult, boxCount_eq_sum_choose_slotMult] at *
  have hsum : ∑ col : Bool, ∑ q ∈ orderedPairs a ×ˢ orderedPairs b, slotMult f q col ≤
      ∑ col : Bool, ∑ q ∈ orderedPairs a ×ˢ orderedPairs b, ((slotMult f q col).choose 2 + 1) :=
    Finset.sum_le_sum (fun col _ => Finset.sum_le_sum (fun q _ => le_choose_two_add_one _))
  have hconst : ∑ col : Bool, ∑ q ∈ orderedPairs a ×ˢ orderedPairs b, ((slotMult f q col).choose 2 + 1) =
      (∑ col : Bool, ∑ q ∈ orderedPairs a ×ˢ orderedPairs b, (slotMult f q col).choose 2) +
      2 * a.choose 2 * b.choose 2 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_product, card_orderedPairs, Finset.card_univ, Fintype.card_bool,
      Fintype.sum_bool]
    ring
  omega

/-- Alm & Miller Lemma 4.1 (layer bound for box-free colorings):
if `f : Coloring3D a b c` is box-free, then `c * ρ(a, b) ≤ 2 * C(a, 2) * C(b, 2)`. -/
theorem layer_bound_of_isBoxFree {a b c : ℕ} (f : Coloring3D a b c) (hf : IsBoxFree f) :
    c * rho a b ≤ 2 * a.choose 2 * b.choose 2 := by
  have h := layer_box_bound f
  rw [(isBoxFree_iff_boxCount_eq_zero f).mp hf, zero_add] at h
  exact h

/-- Supremum height `N(a, b) ∈ ℕ ∪ {∞}` of a box-free 2-coloring of `[a] × [b] × [c]`.
Equals `⊤` whenever `ρ(a, b) = 0` (since a rectangle-free layer may be repeated indefinitely). -/
noncomputable def NGrid (a b : ℕ) : ENat :=
  ⨆ (c : ℕ) (_ : ∃ f : Coloring3D a b c, IsBoxFree f), (c : ENat)

/-- If `[a] × [b] × [c]` admits a box-free 2-coloring, then `c ≤ N(a, b)`. -/
theorem le_NGrid_of_isBoxFree {a b c : ℕ} (f : Coloring3D a b c) (hf : IsBoxFree f) :
    (c : ENat) ≤ NGrid a b := by
  unfold NGrid
  exact le_iSup₂_of_le c ⟨f, hf⟩ le_rfl

/-- If every box-free 2-coloring of `[a] × [b] × [c]` satisfies `c ≤ L`, then `N(a, b) ≤ L`. -/
theorem NGrid_le_of_all_le {a b L : ℕ}
    (h : ∀ {c : ℕ} (f : Coloring3D a b c), IsBoxFree f → c ≤ L) :
    NGrid a b ≤ (L : ENat) := by
  unfold NGrid
  refine iSup₂_le (fun c hc => ?_)
  rcases hc with ⟨f, hf⟩
  exact Nat.cast_le.mpr (h f hf)

/-- Alm & Miller Lemma 4.1 in `ENat`: whenever `ρ(a, b) > 0`,
`N(a, b) ≤ ⌊2 * C(a, 2) * C(b, 2) / ρ(a, b)⌋`. -/
theorem NGrid_le_layer_bound {a b : ℕ} (hrho : 0 < rho a b) :
    NGrid a b ≤ ((2 * a.choose 2 * b.choose 2 / rho a b : ℕ) : ENat) := by
  refine NGrid_le_of_all_le (fun f hf => ?_)
  have hb := layer_bound_of_isBoxFree f hf
  exact (Nat.le_div_iff_mul_le hrho).mpr hb

/-- Whenever `ρ(a, b) = 0`, repeating a rectangle-free `a × b` layer produces box-free
colorings of arbitrary height, so `N(a, b) = ∞`. -/
theorem NGrid_eq_top_of_rho_eq_zero {a b : ℕ} (hrho : rho a b = 0) :
    NGrid a b = ⊤ := by
  rcases exists_coloring2D_rectCount_eq_rho a b with ⟨g, hg⟩
  rw [hrho] at hg
  have hnoRect : ∀ x₁ x₂ y₁ y₂, ¬ IsMonoRect g x₁ x₂ y₁ y₂ := by
    intro x₁ x₂ y₁ y₂ hr
    have hmem : ((x₁, x₂), (y₁, y₂)) ∈ (orderedPairs a ×ˢ orderedPairs b).filter
        (fun q => IsMonoRect g q.1.1 q.1.2 q.2.1 q.2.2) := by
      simp [orderedPairs, hr, hr.1, hr.2.1]
    have hpos : 0 < rectCount g := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  rw [eq_top_iff]
  refine le_of_forall_lt (fun x hx => ?_)
  lift x to ℕ using ne_top_of_lt hx
  have hbf : IsBoxFree (fun (i : Fin a) (j : Fin b) (_ : Fin (x + 1)) => g i j) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hbox
    rcases hbox with ⟨hx1, hy1, _, _, h12, _, h21, _, h22, _⟩
    exact hnoRect x₁ x₂ y₁ y₂ ⟨hx1, hy1, h12, h21, h22⟩
  have hle := le_NGrid_of_isBoxFree _ hbf
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self x) hle

end BoxFree
