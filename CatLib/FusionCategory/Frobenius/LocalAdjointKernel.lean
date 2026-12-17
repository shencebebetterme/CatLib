/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:52:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalAdjointClasses
public import CatLib.FusionCategory.Grading.DimensionDescent

/-! # The faithful kernel grading on the neutral component (§9.1) -/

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

variable [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading ℂ C G)
    (π : fusionUniversalGradingGroup ℂ C →* G)
    (fac : ∀ i, π ((fusionUniversalGrading ℂ C).degree i) = γ.degree i)
    [Fintype (SimpleClass γ.neutralClasses.Category)]

local notation "S" => γ.neutralClasses

/-- Restrict universal degrees to the neutral component and corestrict
their range to the actual kernel. -/
def kernelGrading : FusionGrading ℂ (S).Category π.ker where
  degree i := ⟨(fusionUniversalGrading ℂ C).degree ((S).simpleEquiv i).1, by
    rw [MonoidHom.mem_ker,fac]
    exact ((S).simpleEquiv i).property⟩
  mul_degree i j l h := by
    let δ := (fusionUniversalGrading ℂ C).pullback (S).property.ι
      (fun i => ((S).simpleEquiv i).1) (fun i => ((S).underlyingRepIso i).symm)
    exact Subtype.ext (δ.mul_degree i j l h)

/-- The kernel grading is faithful even when the original grading is not. -/
theorem kernelGrading_faithful : (kernelGrading γ π fac).IsFaithful := by
  intro g
  obtain ⟨i,hi⟩ := fusionUniversalGrading_faithful ℂ C g.val
  have hm : (S).mem i := by
    change γ.degree i = 1
    rw [← fac,hi]
    exact g.property
  obtain ⟨j,hj⟩ := (S).simpleEquiv.surjective ⟨i,hm⟩
  refine ⟨j,Subtype.ext ?_⟩
  change (fusionUniversalGrading ℂ C).degree ((S).simpleEquiv j).1 = _
  rw [hj]
  exact hi

/-- The neutral subcategory of this kernel grading is exactly the
ambient adjoint part, tested on the underlying object. -/
theorem kernelGrading_neutral (Y : (S).Category) :
    (kernelGrading γ π fac).neutralClasses.property Y ↔
    adjointSubcategory (⊤ : ObjectProperty C) Y.obj := by
  let F := (S).property.ι
  let : F.PreservesMonomorphisms := (S).property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let A := ambientAdjoint C
  have h : (kernelGrading γ π fac).neutralClasses = A.comapTensor F := by
    apply SetLike.ext
    intro i
    let j := ((S).simpleEquiv i).1
    let e : j.rep ≅ F.obj i.rep := (S).underlyingRepIso i
    change (kernelGrading γ π fac).degree i = 1 ↔ A.property (F.obj i.rep)
    have m : A.property (F.obj i.rep) ↔ A.property j.rep :=
      ⟨A.isTensor.of_iso e.symm,A.isTensor.of_iso e⟩
    rw [m,A.simple_rep,show A = _ from ambientAdjoint_eq_neutral (C := C)]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [h,A.comapTensor_property,show A.property = _ from ambientAdjoint_property (C := C)]
  rfl

end CatLib.Frobenius.LocalChain
