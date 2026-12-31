/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:31:13 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.HomFieldBasis
public import CatLib.FusionCategory.Frobenius.BraidedFieldEntries

/-! # Composition of a split braided form with a change of scalars

A basis over the number field gives a basis over the intermediate field,
then one over the possibly much larger ground field. This avoids a choice
of embedding of that ground field in the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1320000

open Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

open Module Semisimple
open scoped TensorProduct

structure BraidedModel (R : Type) [Field R] (k : Type*) [Field k] [Algebra R k]
    (C : Type*) [Category* C] [BraidedFusionCategory k C] where
  D : Type 1
  [category : Category.{0} D]
  [fusion : BraidedFusionCategory R D]
  split : IsSplit R D
  J : D ⥤ C
  [additive : J.Additive]
  [braided : J.Braided]
  [essSurj : J.EssSurj]
  hom (X Y : D) : ∃ e : k ⊗[R] (X ⟶ Y) ≃ₗ[k] (J.obj X ⟶ J.obj Y),
    ∀ v, e (1 ⊗ₜ[R] v) = J.map v

attribute [instance] BraidedModel.category BraidedModel.fusion BraidedModel.additive
  BraidedModel.braided BraidedModel.essSurj

variable {K : Type} {k : Type*} [Field K] [Field k] [CharZero K] [IsAlgClosed K]
    {R : IntermediateField ℚ K} {B D : Type 1} {C : Type*} [Category.{0} B] [Category.{0} D]
    [Category* C] [BraidedFusionCategory K B] [BraidedFusionCategory k C]
    [BraidedFusionCategory R D] (a : BraidedBaseChange K k B C) (F : D ⥤ B)
    (h : IsScalarExtension R F)

include h in
theorem model_hom [F.Additive] [Algebra R k] (eq : ∀ r : R, algebraMap R k r = a.field (r : K)) (X Y : D) :
    ∃ e : k ⊗[R] (X ⟶ Y) ≃ₗ[k] (a.F.obj (F.obj X) ⟶ a.F.obj (F.obj Y)),
      ∀ v, e (1 ⊗ₜ[R] v) = a.F.map (F.map v) := by
  obtain ⟨u,hu⟩ := h.hom X Y
  let b := finBasis R (X ⟶ Y)
  obtain ⟨c,hc⟩ := map_basis a _ _ ((b.baseChange K).map u)
  let E := (b.baseChange k).equiv c (Equiv.refl _)
  have on_b (i) : E (1 ⊗ₜ[R] b i) = a.F.map (F.map (b i)) := by
    rw [show 1 ⊗ₜ[R] b i = (b.baseChange k) i from (Basis.baseChange_apply ..).symm]
    unfold E
    rw [Basis.equiv_apply,Equiv.refl_apply,hc,Basis.map_apply,Basis.baseChange_apply,hu]
  refine ⟨E,?_⟩
  intro v
  rw [← b.sum_repr v,TensorProduct.tmul_sum,map_sum,F.map_sum,a.F.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have pull (r : R) : (1 : k) ⊗ₜ[R] (r • b i) = algebraMap R k r • ((1 : k) ⊗ₜ[R] b i) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,← Algebra.smul_def,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
  rw [pull,map_smul,on_b,h.map_smul,a.map_smul,eq]

include a h in
theorem model_of_extension [F.Additive] [F.Braided] (split : IsSplit R D) :
    ∃ _ : Algebra R k, Nonempty (BraidedModel R k C) := by
  let := h.essSurj
  let : Algebra R k := (a.field.comp (algebraMap R K)).toAlgebra
  exact ⟨inferInstance,⟨{
    D := D, split := split, J := F ⋙ a.F
    hom := model_hom a F h (fun _ => rfl) }⟩⟩

end CatLib.Frobenius.Fields
