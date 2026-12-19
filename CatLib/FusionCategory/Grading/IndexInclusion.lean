/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:15:07 +08:00
-/
module

public import CatLib.FusionRing.Grading.SpectrumInclusion
public import CatLib.FusionRing.BasisEmbedding
public import CatLib.FusionCategory.Grading.GeneratorIndex
public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # The spectral index in a full fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option maxHeartbeats 850000
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] fusionCategory
variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass S.Category)]
set_option backward.isDefEq.respectTransparency false
/-- The inclusion on integral fusion algebras, in the matrix models. -/
def fusionInclusion : fusionMatrixAlgebra (C := S.Category) k →+* fusionMatrixAlgebra (C := C) k := by
  obtain ⟨_,_⟩ := S.exactInclusion
  exact (ModularDimension.pullCharacter S.property.ι
    (grothendieckFusionEquiv (C := C) k).toRingHom).comp (grothendieckFusionEquiv k).symm.toRingHom

theorem fusionInclusion_obj (X : S.Category) :
    S.fusionInclusion (fusionObjectClass k X) = fusionObjectClass k X.obj := by
  rw [← grothendieckFusionEquiv_of]
  simp only [fusionInclusion,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply,ModularDimension.pullCharacter,GrothendieckRing.lift_of]
  exact grothendieckFusionEquiv_of k X.obj

theorem fusionInclusion_injective : Function.Injective S.fusionInclusion := by
  let e : SimpleClass S.Category ↪ SimpleClass C :=
    ⟨fun i => (S.simpleEquiv i).1,fun _ _ h => S.simpleEquiv.injective (Subtype.ext h)⟩
  let B := fusionBasedRingData (C := S.Category) k
  let P := fusionBasedRingData (C := C) k
  have onBasis (i) : S.fusionInclusion (B.basis i) = P.basis (e i) := by
    change S.fusionInclusion (fusionClassBasis k i) = fusionClassBasis k (S.simpleEquiv i).1
    rw [← fusionObjectClass_rep,← fusionObjectClass_rep,S.fusionInclusion_obj]
    exact fusionObjectClass_iso k (S.underlyingRepIso i).symm
  have eq := B.toPositiveBasis.repr_embedding P.toPositiveBasis S.fusionInclusion e onBasis
  intro a b he
  apply B.basis.repr.injective
  ext i
  exact (eq a i).symm.trans (by rw [he,eq])

theorem tensorIndex_obj (X : S.Category) : tensorIndex k X.obj = tensorIndex k X := by
  let B := fusionBasedRingData (C := S.Category) k
  let P := fusionBasedRingData (C := C) k
  unfold tensorIndex
  rw [← S.fusionInclusion_obj]
  refine B.toPositiveBasis.index_embedding P.toPositiveBasis _ S.fusionInclusion_injective _ ?_
  rw [S.fusionInclusion_obj]
  have d := fusionFPDim_map k S.property.ι (fun _ _ => Iso.refl _) (Iso.refl _) X
  rw [fusionFPDim_eq_basedRing,fusionFPDim_eq_basedRing] at d
  exact d
end CatLib.ClosedSimpleClasses
