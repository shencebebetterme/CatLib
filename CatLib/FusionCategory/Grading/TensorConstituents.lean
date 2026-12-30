/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:38:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.FusionCategory.Grading.TensorRelation

/-! # Transporting tensor subcategories through simple constituents

For a tensor functor, a simple of the target may occur in several simple
images. This is especially important for a diagonal block of a multifusion
quotient, where the individual images need not even lie in the block.
We record the four facts about the relation on simple objects needed for
nilpotence and cyclic towers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 500000

namespace TensorRelation
variable {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (R : TensorRelation k C D)

theorem image_tensor {P : ObjectProperty C} (h : IsTensorSubcategory P) :
    IsTensorSubcategory (R.image P) := by
  let := SimpleClass.fintype k D
  let S : ClosedSimpleClasses k D := {
    mem x := ∃ i : SimpleClass C, P i.rep ∧ R.occurs i x
    unit := ⟨fusionUnitClass k, h.of_iso (fusionUnitClassRepIso k).symm h.unit, R.unit⟩
    dual := by
      rintro x ⟨i,hi,r⟩
      let := simple_rightDual k i.rep
      exact ⟨fusionDualClass k i, h.of_iso (SimpleClass.repOfIso _).symm (h.dual hi).2, R.dual r⟩
    mul := by
      rintro x y z ⟨i,hi,r⟩ ⟨j,hj,s⟩ coeff
      obtain ⟨l,t,f,hf⟩ := R.mul (z := z) r s
        (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero coeff))
      let := mono_of_nonzero_from_simple hf
      exact ⟨l,h.of_mono f (h.tensor hi hj),t⟩ }
  exact S.isTensor

/-- The adjoint of the image lies in the image of the adjoint. -/
theorem adjoint_image_le (P : ObjectProperty C) :
    adjointSubcategory (R.image P) ≤ R.image (adjointSubcategory P) := by
  have t := R.image_tensor (P := adjointSubcategory P) (tensorSerreClosure_isTensor _)
  intro Y hy
  apply hy _ t (t.serre k)
  rintro V ⟨X,hx,sx,⟨e⟩⟩
  let x := SimpleClass.of X
  let ex : x.rep ≅ X := SimpleClass.repOfIso X
  obtain ⟨i,hi,r⟩ := hx x ⟨ex.hom, fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ z)⟩
  let := simple_rightDual k x.rep
  let := simple_rightDual k i.rep
  let dx : (fusionDualClass k x).rep ≅ Xᘁ :=
    SimpleClass.repOfIso (x.repᘁ : D) ≪≫
      ⟨ex.invᘁ, ex.homᘁ, by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩
  apply t.of_iso ((ex ⊗ᵢ dx) ≪≫ e.symm)
  intro z hz
  obtain ⟨l,rl,f,hf⟩ := R.mul r (R.dual r) hz
  let di : (fusionDualClass k i).rep ≅ i.repᘁ := SimpleClass.repOfIso _
  have base : adjointSubcategory P (i.rep ⊗ i.repᘁ) :=
    fun _ _ _ j => j _ ⟨i.rep,hi,inferInstance,⟨Iso.refl _⟩⟩
  let := mono_of_nonzero_from_simple hf
  have a : IsTensorSubcategory (adjointSubcategory P) := tensorSerreClosure_isTensor _
  exact ⟨l, a.of_mono f (a.of_iso (Iso.refl _ ⊗ᵢ di.symm) base), rl⟩

/-- A nilpotent tower descends to the image of the unit subcategory. -/
theorem adjoint_tower_le (nil : IsNilpotentFusion C) :
    ∃ n : ℕ, adjointSubcategory^[n] (R.image ⊤) ≤ R.image IsSumOfTensorUnits := by
  obtain ⟨n,h⟩ := nil
  refine ⟨n,?_⟩
  have le (m : ℕ) : adjointSubcategory^[m] (R.image ⊤) ≤ R.image (tensorUpperCentral m) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', tensorUpperCentral]
      exact (adjointSubcategory_mono ih).trans (R.adjoint_image_le _)
  exact (le n).trans (R.image_mono (fun X => (h X).mp))

end TensorRelation

namespace TensorConstituents
variable {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (R : TensorConstituents k C D)

theorem image_unit : R.image IsSumOfTensorUnits = IsSumOfTensorUnits := by
  funext X
  apply propext
  rw [← simpleSupport_unit_iff k]
  constructor
  · intro h j f
    obtain ⟨i,hi,r⟩ := h j f
    have eq : i = fusionUnitClass k :=
      (simpleSupport_unit_iff k _).mpr hi i ⟨𝟙 _, id_nonzero _⟩
    exact R.from_unit (eq ▸ r)
  · intro h j f
    have eq : j = fusionUnitClass k := h j f
    subst j
    refine ⟨fusionUnitClass k, ?_, R.unit⟩
    rw [← tensorSerreClosure_unit k]
    have e := tensorSerreClosure_isTensor (fun X : C => X = 𝟙_ C)
    exact e.of_iso (fusionUnitClassRepIso k).symm e.unit

/-- A nilpotent category has nilpotent image, possibly a proper
subcategory of the target. -/
theorem adjoint_tower (nil : IsNilpotentFusion C) :
    ∃ n : ℕ, adjointSubcategory^[n] (R.image ⊤) ≤ IsSumOfTensorUnits := by
  obtain ⟨n,h⟩ := R.adjoint_tower_le nil
  exact ⟨n,h.trans R.image_unit.le⟩

/-- If the relation covers every simple, nilpotence descends. -/
theorem nilpotent (surj : ∀ j, ∃ i, R.occurs i j) (nil : IsNilpotentFusion C) :
    IsNilpotentFusion D := by
  obtain ⟨n,h⟩ := R.adjoint_tower nil
  have e (m : ℕ) : adjointSubcategory^[m] (R.image ⊤) = tensorUpperCentral m := by
    induction m with
    | zero => exact R.image_top surj
    | succ m ih => rw [Function.iterate_succ_apply', ih, tensorUpperCentral]
  rw [e] at h
  exact ⟨n,fun X => ⟨h X,units_le_upperCentral n X⟩⟩

end TensorConstituents
end CatLib
