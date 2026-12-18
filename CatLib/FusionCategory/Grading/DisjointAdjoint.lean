/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:27:39 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MaximalSymmetricGrading
public import CatLib.FusionCategory.SubcategoryProduct
public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint

/-! # Disjoint subcategories and the adjoint of a braided image -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- If two fusion subcategories meet only on sums of units, their
simples centralize each other projectively. -/
theorem disjoint_adjoint (S T : Sub)
    (d : ∀ i, S.mem i → T.mem i → i = fusionUnitClass k) : S ≤ T.adjoint.centralizer := by
  apply (property_le_iff ..).mp
  rw [centralizer,centralizerClasses_property,property_adjoint,
    braidedCentralizer_adjoint_eq_projective]
  intro X hx Y hy U V _ _ a b _ _
  let := simple_tensorProduct d (S.property.prop_of_mono a hx) (T.property.prop_of_mono b hy)
  exact exists_unit_smul_id (split_of_isAlgClosed C k _) (doubleBraiding U V)

variable {D : Type*} [Category* D] [BraidedFusionCategory k D] [Fintype (SimpleClass D)]
  (j : LinearBraidedEmbedding k D C)
local notation "I" => FusionImage.classes k j.F j.ff

theorem image_adjoint (X : D) (h : adjointSubcategory (⊤ : ObjectProperty D) X) :
    (I).adjoint.property (j.F.obj X) := by
  let F := j.F
  let S := (I).adjoint
  let := Semisimple.isRightAdjoint k F (IsMultifusionCategory.semisimple (k := k))
  let K := S.comapTensor F
  apply (S.comapTensor_property F _).mp
  apply h K.property K.isTensor (K.isTensor.serre k)
  rintro _ ⟨V,_,v,⟨e⟩⟩
  apply K.isTensor.of_iso e.symm
  apply (S.comapTensor_property F _).mpr
  let r : F.obj (Vᘁ : D) ≅ (F.obj V)ᘁ :=
    rightDualIso (mapExactPairing F V (Vᘁ)) HasRightDual.exact
  apply S.isTensor.of_iso ((Functor.Monoidal.μIso F V (Vᘁ)).symm ≪≫
    whiskerLeftIso (F.obj V) r).symm
  have mem := (FusionImage.property k j.F j.ff _).mpr (j.F.obj_mem_essImage V)
  rw [show S.property = _ from (I).property_adjoint]
  exact fun _ _ _ gen => gen _ ⟨F.obj V,mem,FusionImage.simple k j.F j.ff V,⟨Iso.refl _⟩⟩

theorem image_perfect (h : ∀ X : D, adjointSubcategory (⊤ : ObjectProperty D) X) :
    (I).adjoint = I := by
  refine le_antisymm (I).adjoint_le_self ((property_le_iff ..).mp ?_)
  intro X hx
  obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k j.F j.ff _).mp hx
  exact (I).adjoint.isTensor.of_iso e (image_adjoint j V (h V))

end CatLib.ClosedSimpleClasses
