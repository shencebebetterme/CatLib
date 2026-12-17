/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:43:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalAdjointClasses
public import CatLib.FusionCategory.Dimension.CategoricalImage

/-! # The intrinsic adjoint of a subcategory inside its ambient category -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

attribute [local instance] ClosedSimpleClasses.fusionCategory
variable [Fintype (SimpleClass C)] (S : ClosedSimpleClasses ℂ C) [Fintype (SimpleClass S.Category)]

/-- The inclusion from the intrinsic adjoint part of S to C. -/
abbrev adjointInclusion : (ambientAdjoint S.Category).Category ⥤ C :=
  (ambientAdjoint S.Category).property.ι ⋙ S.property.ι

/-- The adjoint category calculated inside S has exactly the fusion image
generated in C by the pairs YY* for Y simple in S. -/
theorem adjoint_image :
    FusionImage.classes ℂ (adjointInclusion S)
      (Functor.FullyFaithful.ofFullyFaithful (adjointInclusion S)) = adjointClasses S := by
  let F := S.property.ι
  let : F.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let J := adjointInclusion S
  let ff := Functor.FullyFaithful.ofFullyFaithful J
  let A := FusionImage.classes ℂ J ff
  let E := adjointClasses S
  apply le_antisymm
  · rw [← ClosedSimpleClasses.property_le_iff]
    intro X h
    obtain ⟨Y,⟨e⟩⟩ := (FusionImage.property ℂ J ff X).mp h
    apply E.isTensor.of_iso e
    apply (E.comapTensor_property F Y.obj).mp
    have hy := (congrFun (ambientAdjoint_property (C := S.Category)) Y.obj).mp Y.property
    let P := E.comapTensor F
    apply hy P.property P.isTensor (P.isTensor.serre ℂ)
    rintro V ⟨Z,_,hz,⟨v⟩⟩
    apply P.isTensor.of_iso v.symm
    apply (E.comapTensor_property F _).mpr
    rw [show E.property = _ from adjointClasses_property S]
    exact fun _ _ _ closed => closed _ ⟨Z.obj,Z.property,S.simple_underlying Z,⟨Iso.refl _⟩⟩
  · rw [← ClosedSimpleClasses.property_le_iff,adjointClasses_property]
    intro X h
    apply h A.property A.isTensor (A.isTensor.serre ℂ)
    rintro V ⟨Y,hy,sy,⟨v⟩⟩
    apply A.isTensor.of_iso v.symm
    apply (FusionImage.property ℂ J ff _).mpr
    let Z : S.Category := ⟨Y,hy⟩
    have sz : Simple Z := @Functor.simple_of_simple_obj _ _ _ _ _ _ F _ _ _ _ Z sy
    have hz : (ambientAdjoint S.Category).property (Z ⊗ Zᘁ) := by
      rw [ambientAdjoint_property]
      exact fun _ _ _ closed => closed _ ⟨Z,True.intro,sz,⟨Iso.refl _⟩⟩
    exact ⟨⟨_,hz⟩,⟨Iso.refl _⟩⟩

theorem adjoint_categoricalDim :
    (adjointClasses S).categoricalDim = (ambientAdjoint S.Category).categoricalDim := by
  let := SimpleClass.fintype ℂ (ambientAdjoint S.Category).Category
  let t := simpleDoubleDualIso (C := (ambientAdjoint S.Category).Category) ℂ
  rw [← adjoint_image,(ambientAdjoint S.Category).categoricalDim_eq_intrinsic t]
  exact FusionImage.categoricalDim ℂ _ _ t

theorem adjoint_fpDim :
    (adjointClasses S).fpDim = (ambientAdjoint S.Category).fpDim := by
  let := SimpleClass.fintype ℂ (ambientAdjoint S.Category).Category
  rw [← adjoint_image,FusionImage.fpDim]
  rfl

end CatLib.Frobenius.LocalChain
