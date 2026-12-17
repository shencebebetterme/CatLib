/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:51:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MaximalSymmetric
public import CatLib.TensorCategory.Crossed.Support
public import CatLib.TensorCategory.Semisimple.BraidedQuotientGrading

/-! # The abelian grading of the centralizer (EGNO 9.14.13) -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe v
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- Pull an ambient subcategory back to S. Inclusion of the ambient
adjoint in K guarantees that the intrinsic adjoint of S lies in the pullback. -/
theorem intrinsic_adjoint_le_comap (S K : Sub) (le : S.adjoint ≤ K) :
    letI := S.fusionCategory
    adjointSubcategory (⊤ : ObjectProperty S.Category) ≤ (fun Y => K.property Y.obj) := by
  let := S.fusionCategory
  let := Fintype.ofEquiv {i // S.mem i} S.simpleEquiv.symm
  let : S.property.ι.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let F := S.property.ι
  let P := K.comapTensor F
  have incl := (property_le_iff ..).mpr le
  rw [property_adjoint] at incl
  intro Y h
  apply (K.comapTensor_property F Y).mp
  apply h P.property P.isTensor (P.isTensor.serre k)
  rintro V ⟨X,_,hx,⟨e⟩⟩
  apply P.isTensor.of_iso e.symm
  apply (K.comapTensor_property F _).mpr
  have gen : adjointSubcategory S.property (X.obj ⊗ X.objᘁ) :=
    fun _ _ _ closed => closed _ ⟨X.obj,X.property,S.simple_underlying X,⟨Iso.refl _⟩⟩
  exact incl _ gen

/-- The neutral component is precisely K as a full subcategory of K′.
The grading group is abelian and any other faithful grading with the
same neutral component differs by an isomorphism on its degrees. -/
theorem centralizerGrading_of_maximal_symmetric (K : Sub)
    (hm : Maximal (fun S : Sub => S ≤ S.centralizer) K) (nil : IsNilpotentFusion C) :
    letI := centralizerBraidedFusionCategory k K.property
    HasUniqueAbelianGrading.{v} k (C := K.centralizer.Category) (IsMultifusionCategory.semisimple (k := k))
      (fun X => K.property X.obj) := by
  let := centralizerBraidedFusionCategory k K.property
  let S := K.centralizer
  let := Fintype.ofEquiv {i // S.mem i} S.simpleEquiv.symm
  let : S.property.ι.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let F := S.property.ι
  let P := K.comapTensor F
  have eq : P.property = (fun X => K.property X.obj) := by
    funext X
    exact propext (K.comapTensor_property F X)
  rw [← eq]
  apply exists_unique_faithful_abelian_grading k (IsMultifusionCategory.semisimple (k := k))
      (⟨P.property,P.isTensor,P.isTensor.serre k,?_⟩ : TensorSerreOverAdjoint S.Category)
  rw [eq]
  exact S.intrinsic_adjoint_le_comap K (K.adjoint_centralizer_le_of_maximal_symmetric hm nil)

/-- Every nilpotent braided fusion category contains a maximal
symmetric subcategory K with (K′)ₐ𝒹 contained in K. -/
theorem exists_symmetric_centralizer_adjoint (nil : IsNilpotentFusion C) :
    ∃ K : Sub, Maximal (fun S : Sub => S ≤ S.centralizer) K ∧ K.centralizer.adjoint ≤ K := by
  classical
  let : Finite (Sub) := Finite.of_injective (fun S : Sub => S.mem) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    cases h
    rfl)
  obtain ⟨K,_,hm⟩ := Finite.exists_le_maximal (p := fun S : Sub => S ≤ S.centralizer)
    ((trivial (C := C) k).centralizer.trivial_le)
  exact ⟨K,hm,K.adjoint_centralizer_le_of_maximal_symmetric hm nil⟩

end CatLib.ClosedSimpleClasses

