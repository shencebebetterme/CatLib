/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:00:04 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.RecouplingTangentVertex

/-! # Normalizing a primitive of an associator variation

For a primitive `u` of the recoupling tangent, the differentiated triangle
identifies the coefficients `u(a,1;a)` and `u(1,b;b)` whenever `a ⊗ b` has
a nonzero channel. Setting one input to the unit shows that they all agree.
Subtracting the resulting scalar times the identity tensorator leaves the
coboundary unchanged and kills every comparison involving the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory MonoidalCategory CatLib.Affine CatLib.DavydovYetter
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} (A : N.Recoupling k) (u : TwoCochain (𝟭 A.Space))
    (D : N.Recoupling (DualNumber k))

/-- The entrywise differential, with zero extensions on all inactive slots. -/
theorem linearized_entry (h : -(d₂ (𝟭 A.Space) k u) = A.tangentCochain D)
    (a b c d x y : I) (i j l m : M) :
    (∑ r, A.vertexEntry u a b x i r * A.F a b c d (x,r,j) (y,l,m)) +
      (∑ r, A.vertexEntry u x c d j r * A.F a b c d (x,i,r) (y,l,m)) =
    (D.F a b c d (x,i,j) (y,l,m)).snd +
      ((∑ r, A.F a b c d (x,i,j) (y,r,m) * A.vertexEntry u b c y r l) +
       (∑ r, A.F a b c d (x,i,j) (y,l,r) * A.vertexEntry u a y d r m)) := by
  by_cases hq : N.rightValid a b c d (y,l,m)
  · exact A.linearized_entry_valid u D h _ _ _ _ _ _ _ _ _ _ hq
  have hz (p : Path I M) : A.F a b c d p (y,l,m) = 0 := by
    by_contra hn
    exact hq (A.supportF _ _ _ _ _ _ hn).2
  have hd : D.F a b c d (x,i,j) (y,l,m) = 0 := by
    by_contra hn
    exact hq (D.supportF _ _ _ _ _ _ hn).2
  simp only [rightValid, Bool.and_eq_true] at hq
  rcases not_and_or.mp hq with hl | hm
  · have he (r : M) : A.F a b c d (x,i,j) (y,l,r) = 0 := by
      by_contra hn
      exact hl (Bool.and_eq_true _ _ |>.mp (A.supportF _ _ _ _ _ _ hn).2).1
    simp [hz, hd, he, A.vertexEntry_invalid_col u _ hl]
  · have he (r : M) : A.F a b c d (x,i,j) (y,r,m) = 0 := by
      by_contra hn
      exact hm (Bool.and_eq_true _ _ |>.mp (A.supportF _ _ _ _ _ _ hn).2).2
    simp [hz, hd, he, A.vertexEntry_invalid_col u _ hm]

/-- The unit entries of a primitive agree along every allowed vertex. -/
theorem unit_entry_eq (h : -(d₂ (𝟭 A.Space) k u) = A.tangentCochain D)
    (a b d : I) (i : M) (hi : N.allows a b d i) :
    A.vertexEntry u a N.unit a N.unitSlot N.unitSlot =
      A.vertexEntry u N.unit b b N.unitSlot N.unitSlot := by
  have he := A.linearized_entry u D h a N.unit b d a b N.unitSlot i N.unitSlot i
  have h₁ (r : M) : A.F a N.unit b d (a,r,i) (b,N.unitSlot,i) =
      if r = N.unitSlot then 1 else 0 := by
    by_cases hr : r = N.unitSlot
    · simp [hr, A.triangle a b d i hi]
    · rw [ite_eq_right hr]
      by_contra hn
      have hv := (A.supportF _ _ _ _ _ _ hn).1
      simp [leftValid, N.unit_right, hr] at hv
  have h₂ (r : M) : A.F a N.unit b d (a,N.unitSlot,r) (b,N.unitSlot,i) =
      if r = i then 1 else 0 := by
    by_cases hr : N.allows a b d r
    · simp [A.triangle a b d r hr, eq_comm]
    · have ne : r ≠ i := by rintro rfl; contradiction
      rw [ite_eq_right ne]
      by_contra hn
      have hv := (A.supportF _ _ _ _ _ _ hn).1
      simp [leftValid, hr] at hv
  apply add_right_cancel (b := A.vertexEntry u a b d i i)
  simpa [h₁, h₂, A.triangle a b d i hi, D.triangle a b d i hi, mul_ite, ite_mul] using he

/-- Normalization required by the vertex gauge group. -/
def Normalized : Prop :=
  ∀ a b c i j, a = N.unit ∨ b = N.unit → A.vertexEntry u a b c i j = 0

theorem normalized_of_unit_zero (h : -(d₂ (𝟭 A.Space) k u) = A.tangentCochain D)
    (hz : A.vertexEntry u N.unit N.unit N.unit N.unitSlot N.unitSlot = 0) : A.Normalized u := by
  intro a b c i j hu
  by_cases hi : N.allows a b c i
  · by_cases hj : N.allows a b c j
    · rcases hu with rfl | rfl
      · simp only [N.unit_left, decide_eq_true_eq] at hi hj
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨_, rfl⟩ := hj
        exact (A.unit_entry_eq u D h N.unit b b N.unitSlot (by simp [N.unit_left])).symm.trans hz
      · simp only [N.unit_right, decide_eq_true_eq] at hi hj
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨_, rfl⟩ := hj
        exact (A.unit_entry_eq u D h a N.unit a N.unitSlot (by simp [N.unit_right])).trans hz
    · exact A.vertexEntry_invalid_col u i hj
  · exact A.vertexEntry_invalid_row u j hi

/-- A primitive exists for every tangent recoupling when conventional `H³` vanishes.
Its sign is chosen for row matrices acting by `Uₗ F Uᵣ⁻¹`. -/
theorem exists_normalized_primitive [Subsingleton (H3 A.Space k)]
    (hD : D.map (residueDual k).toRingHom = A) :
    ∃ v : TwoCochain (𝟭 A.Space), -(d₂ (𝟭 A.Space) k v) = A.tangentCochain D ∧ A.Normalized v := by
  let t : ThreeCocycles A.Space k := ⟨A.tangentCochain D, A.tangentCochain_closed D hD⟩
  obtain ⟨v, hv⟩ := (classOf₃_eq_iff A.Space k 0 t).mp (Subsingleton.elim _ _)
  change d₂ (𝟭 A.Space) k v = 0 - A.tangentCochain D at hv
  let r := A.vertexEntry v N.unit N.unit N.unit N.unitSlot N.unitSlot
  have he : -(d₂ (𝟭 A.Space) k (v - r • A.identityPair)) = A.tangentCochain D := by
    rw [map_sub, _root_.map_smul, A.d₂_identityPair, smul_zero, sub_zero, hv, zero_sub, neg_neg]
  refine ⟨_, he, A.normalized_of_unit_zero _ D he ?_⟩
  rw [A.vertexEntry_shift, A.vertexEntry_identity]
  simp [N.unit_left, r]

end CatLib.FusionMultiplicity.Rules.Recoupling
