/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:36:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTensor
public import CatLib.FusionCategory.Frobenius.ComplexLimit
public import Mathlib.SetTheory.Cardinal.Subfield

/-! # Returning a countable family of integral operations to ℂ

Choose the isomorphism of the limit field with the complex numbers
after adjoining all operation coefficients and the designated scalars.
The transported matrices then give simultaneous integral coordinates
for the original operations at a single extension of the place.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Filter PlacePermutation Reynolds UltraLimit
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι I : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}
    {d : I → ℕ}

namespace LocalTensor
open Cardinal
variable {S : Type} [Countable S] (A : S → LocalTensor d ℂ)
    {u : Ultrafilter ℕ} {v : AbsoluteValue ℂ ℝ≥0}

theorem fix_coefficients (u : Ultrafilter ℕ) (v : AbsoluteValue ℂ ℝ≥0)
    (Z : Set ℂ) (hz : Z.Countable) :
    ∃ e : ℂ ≃+* FieldLimit u v, (∀ z ∈ Z, e z = incl u v z) ∧
      ∀ s, (A s).map e.toRingHom = (A s).map (incl u v) := by
  let J := Σ s, (A s).Rows × (A s).Cols
  let f : J → ℂ := fun j => (A j.1).x j.2.1 j.2.2
  let D := Z ∪ Set.range f
  have hd : D.Countable := hz.union (Set.countable_range f)
  let F := Subfield.closure D
  have : Countable F := mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max D).trans
      (max_le (le_aleph0_iff_set_countable.mpr hd) le_rfl))
  obtain ⟨e,he⟩ := complex_equiv u v F
  have h (z : ℂ) (hz : z ∈ D) : e z = incl u v z :=
    he ⟨z,Subfield.subset_closure hz⟩
  refine ⟨e,fun z hz => h z (.inl hz),fun s => ?_⟩
  have eq : (A s).x.map e.toRingHom = (A s).x.map (incl u v) :=
    Matrix.ext fun i j => h _ (.inr ⟨⟨s,i,j⟩,rfl⟩)
  unfold map
  rw [eq]

omit [Countable S] in
theorem integral_pull (e : ℂ ≃+* FieldLimit u v)
    (he : ∀ s, (A s).map e.toRingHom = (A s).map (incl u v))
    (hw : IsNonarchimedean v) (G : GroupTuple d (FieldLimit u v))
    (h : ∀ s, ((A s).map (incl u v)).Integral (absolute u hw) G) :
    ∀ s, (A s).Integral (pull e (absolute u hw)) (mapGroup e.symm.toRingHom G) := by
  have eg : mapGroup e.toRingHom (mapGroup e.symm.toRingHom G) = G := by
    funext i
    exact Units.ext (Matrix.ext fun a b => e.apply_symm_apply _)
  intro s i j
  change absolute u hw (e.toRingHom ((A s).block _ i j)) ≤ 1
  rw [block_map,eg]
  have hs := h s
  rw [← he s] at hs
  exact hs i j

theorem complex_return (hu : Tendsto id (u : Filter ℕ) atTop)
    (Z : Set ℂ) (hz : Z.Countable) (hw : IsNonarchimedean v)
    {a : ℂ} (ha : 1 < v a)
    (G : GroupTuple d (FieldLimit u v))
    (h : ∀ s, ((A s).map (incl u v)).Integral (absolute u hw) G) :
    ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ z ∈ Z, w z = v z) ∧
      IsNonarchimedean w ∧ HasSphericalCompleteness w ∧ Function.Surjective w ∧
      ∃ g : GroupTuple d ℂ, ∀ s, (A s).Integral w g := by
  obtain ⟨e,he,hA⟩ := fix_coefficients A u v Z hz
  refine ⟨pull e (absolute u hw), ?_, ?_, pull_spherical e (spherical hu hw),
    (surjective ha hu hw).comp e.surjective, _, integral_pull A e hA hw G h⟩
  · intro z h
    change absolute u hw (e z) = _
    rw [he z h,abs_incl]
  · intro x y
    change absolute u hw (e (x+y)) ≤ max (absolute u hw (e x)) (absolute u hw (e y))
    rw [map_add]
    exact nonarchimedean u hw _ _

end LocalTensor
end CatLib.Frobenius
