/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:29:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.AdjointCentralizer
public import CatLib.FusionCategory.Grading.AdjointBounds
public import CatLib.FusionCategory.Grading.NilpotentExtension
public import CatLib.FusionCategory.ImageDecomposition

/-! # Nilpotence and self-centralizing fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k D]

section Restriction
variable [FusionCategory k C]

/-- Nilpotence restricts along full tensor embeddings. -/
theorem IsNilpotentFusion.of_embedding (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (nil : IsNilpotentFusion C) : IsNilpotentFusion D := by
  let := SimpleClass.fintype k C
  let S := FusionImage.classes k F ff
  let e := equivalenceToFullImage F ff S.property (FusionImage.property k F ff)
  let : e.functor.Monoidal := monoidalLift S.property F _
  let : e.functor.Additive := ⟨by intros; exact S.property.hom_ext F.map_add⟩
  let : e.functor.Linear k := ⟨by intros; exact S.property.hom_ext (F.map_smul _ _)⟩
  let : e.symm.functor.Monoidal := e.inverseMonoidal
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  exact (S.nilpotent_subcategory nil).of_equivalence (k := k) e.symm
end Restriction

variable [BraidedFusionCategory k C]
local notation "topC" => (⊤ : ObjectProperty C)

private theorem ad_projective {P : ObjectProperty C} (t : IsTensorSubcategory P) :
    braidedCentralizer (adjointSubcategory P) = projectiveCentralizer k P := by
  let := SimpleClass.fintype k C
  have h := braidedCentralizer_adjoint_eq_projective (t.simpleClasses (k := k))
  rwa [IsTensorSubcategory.simpleClasses_property] at h

/-- Move one adjoint step across the centralizer relation. -/
theorem adjoint_centralizer_le {P Q : ObjectProperty C} (p : IsTensorSubcategory P)
    (q : IsTensorSubcategory Q) (h : P ≤ braidedCentralizer (adjointSubcategory Q)) :
    adjointSubcategory P ≤ braidedCentralizer Q := by
  rw [ad_projective k q] at h
  have t : Q ≤ braidedCentralizer (adjointSubcategory P) := by
    rw [ad_projective k p]
    exact fun Y hy X hx => (h X hx Y hy).symm
  exact fun X hx Y hy => (t Y hy X hx).symm

theorem adjoint_iterate_centralizes {P : ObjectProperty C} (p : IsTensorSubcategory P)
    {n : ℕ} (h : adjointSubcategory^[n] P ≤ IsSumOfTensorUnits) :
    adjointSubcategory^[n] topC ≤ braidedCentralizer P := by
  induction n generalizing P with
  | zero =>
    intro X _ Y hy
    obtain ⟨_,⟨e⟩⟩ := h Y hy
    exact (Centralizes.biproduct_right _ (fun _ => (Centralizes.unit_left X).symm)).of_mono_right e.hom
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rw [Function.iterate_succ_apply']
    apply adjoint_centralizer_le k _ p (ih (tensorSerreClosure_isTensor _) h)
    cases n with
    | zero => constructor <;> intros <;> trivial
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact tensorSerreClosure_isTensor _

/-- A self-centralizing subcategory of nilpotency class n gives an ambient
nilpotency bound of 2n, without a nondegeneracy assumption. -/
theorem nilpotent_of_selfCentralizing (F : D ⥤ C) [F.Additive] [F.Monoidal] [F.Linear k]
    (ff : F.FullyFaithful) (self : F.essImage = braidedCentralizer F.essImage)
    (nil : IsNilpotentFusion D) : IsNilpotentFusion C := by
  let := SimpleClass.fintype k C
  let := ff.full
  let := ff.faithful
  obtain ⟨n,h⟩ := (TensorConstituents.ofFunctor k F).adjoint_tower nil
  rw [TensorConstituents.image_top_eq] at h
  have p : IsTensorSubcategory F.essImage := by
    rw [← show (FusionImage.classes k F ff).property = F.essImage from
      funext fun X => propext (FusionImage.property k F ff X)]
    exact (FusionImage.classes k F ff).isTensor
  have t := adjoint_iterate_centralizes k p h
  rw [← self] at t
  apply nilpotent_of_adjoint_le (n := n+n)
  rw [Function.iterate_add_apply]
  exact ((adjointSubcategory_mono.iterate n) t).trans h

end CatLib
