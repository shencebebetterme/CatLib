/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:43:22 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.TannakianTransfer
public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.Witt.PointedCenterCriterion
public import CatLib.FusionCategory.Pointed.GroupSubcategory

/-! # Lagrangian representations over a common braided form -/

@[expose] public section
noncomputable section
namespace CatLib.CommonBraidedForm
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k l : Type} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
    {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D] (r : CommonBraidedForm k l C D)

/-- Exchange the two scalar extensions, keeping the same middle category. -/
def symm : CommonBraidedForm l k D C where
  K := r.K
  B := r.B
  left := r.right
  right := r.left
  labels := r.labels.symm
  lift i := r.lift (r.labels.symm i)
  leftIso i := by simpa using r.rightIso (r.labels.symm i)
  rightIso i := r.leftIso _

variable [CharZero k] [CharZero l]

omit [CharZero l] in
/-- Pull back an individual Tannakian subcategory, retaining its simple labels. -/
theorem tannakian_pull {T : ClosedSimpleClasses l D} (t : T.Tannakian) :
    (r.pull T).Tannakian := by
  let := SimpleClass.fintype k C
  let S := r.pull T
  have sym : S ≤ S.centralizer := by
    intro i hi Y hy
    apply Centralizes.symm
    suffices braidedCentralizer (fun X => X = i.rep) Y from this i.rep rfl
    rw [← centralizerClasses_property k]
    intro j hj X hx
    subst X
    exact (r.centralizes j i).mpr (t.1 (hy j hj) _ ((T.simple_rep _).mpr hi))
  let := S.inheritedSymmetry sym
  let := SymmetricFusionCategory.ofExisting k S.Category
  apply (S.tannakian_iff sym).mpr
  apply IsPositiveSymmetricOver.isTannakian
  intro v
  let i := (S.simpleEquiv v).val
  obtain ⟨n,d⟩ := t.2 (r.labels i).rep ((T.simple_rep _).mpr (S.simpleEquiv v).property)
  have a := S.underlyingRepIso v
  have eq : drinfeldDimension k i.rep = drinfeldDimension k v.rep.obj :=
    quantumDimension_conjugate k a _ _ (drinfeldIso_natural a.hom)
  refine ⟨n,?_⟩
  rw [symmetricDimension_eq_drinfeldDimension, ← drinfeldDimension_map k S.property.ι]
  change drinfeldDimension k v.rep.obj = _
  rw [← eq]
  simpa using (r.drinfeld_int i n).mpr (by simpa using d)

include r in
theorem lagrangian_pull (nd : IsMugerNondegenerate C) (h : HasLagrangianRepresentation l D) :
    HasLagrangianRepresentation k C := by
  obtain ⟨G,g,ft,F,br,add,tf,full,lag⟩ := h
  let : NeZero (Nat.card G : l) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := FiniteGroupRepresentations.symmetricFusionStructure l G
  let := SimpleClass.fintype l (FDRep l G)
  let := SimpleClass.fintype l D
  let := SimpleClass.fintype k C
  let j : LinearBraidedEmbedding l (FDRep l G) D :=
    { F := F, ff := Functor.FullyFaithful.ofFullyFaithful F }
  let T := FusionImage.classes l F j.ff
  let S := r.pull T
  have t : S.Tannakian := r.tannakian_pull (ClosedSimpleClasses.tannakian_image j lag.1)
  let := S.inheritedSymmetry t.1
  let := SimpleClass.fintype k S.Category
  let := isTensorFunctor_of_fusion k S.property.ι
  have d : S.fpDim ^ 2 = fusionGlobalFPDim (C := C) k := by
    rw [show S = r.pull T from rfl, r.fpDim_pull, r.globalFPDim]
    unfold T
    rw [FusionImage.fpDim]
    exact FusionImage.globalFPDim_sq_of_selfCentralizing l F j.ff
      (r.nondegenerate_iff.mp nd) lag.2
  exact IsLagrangianEmbedding.hasLagrangianRepresentation k S.property.ι
    (FusionImage.isLagrangianEmbedding_of_dim_sq k S.property.ι S.property.fullyFaithfulι
      ((S.tannakian_iff t.1).mp t) nd d.symm)

include r in
theorem lagrangian_iff (nd : IsMugerNondegenerate C) :
    HasLagrangianRepresentation k C ↔ HasLagrangianRepresentation l D :=
  ⟨r.symm.lagrangian_pull (r.nondegenerate_iff.mp nd), r.lagrangian_pull nd⟩

end CatLib.CommonBraidedForm
