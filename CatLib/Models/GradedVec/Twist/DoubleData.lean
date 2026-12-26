/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:30:32 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoublePositive
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix
public import CatLib.Models.GradedVec.Twist.DoubleVerlinde

/-! # Comparing modular data of two twisted doubles of one finite group

Character labels use the normalized S-matrix, and the categorical convention
uses the unnormalized matrix. The common normalization is the group order.
The same label permutation intertwines the twists and the actual tensor
multiplicities of the right modules, even when no braided equivalence exists.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory FusionCenter TwistedGradedVec BraidedFusionTrace
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
  braidedFusionCenter braidedFusionRep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G] [Fintype G]

/-- A simultaneous permutation of the projective character tables S and T. -/
structure LabelDataEquiv (ω η : G → G → G → ℂˣ) where
  labels : SimpleLabel ω ≃ SimpleLabel η
  entry : ∀ i j, labelS i j = labelS (labels i) (labels j)
  twist : ∀ i, labelT i = labelT (labels i)

namespace LabelDataEquiv

variable {ω η : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  (t : IsAssociatorCocycle η) (m : IsNormalizedAssociator η)

/-- Express categorical data in the conjugacy-class and projective-irrep basis. -/
def ofCenter (e : ModularDataEquiv ℂ (centerRibbon h) (centerRibbon t)) :
    LabelDataEquiv ω η where
  labels := ((centerClassification h n).trans e.labels).trans (centerClassification t m).symm
  entry i j := by
    rw [← sMatrix_div_card_label h n, ← sMatrix_div_card_label t m, e.entry]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  twist i := by
    rw [← twistScalar_label h n, ← twistScalar_label t m, e.twist]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

variable (e : LabelDataEquiv ω η)

/-- Recover the equivalence of categorical data, including the vacuum. -/
def center : ModularDataEquiv ℂ (centerRibbon h) (centerRibbon t) := by
  let f := ((centerClassification h n).symm.trans e.labels).trans (centerClassification t m)
  have eq (i) : f (centerClassification h n i) = centerClassification t m (e.labels i) := by
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ModularDataEquiv.ofPositive (centerRibbon_positive h) (centerRibbon_positive t)
    (centerRibbon_modular t) f ?_ ?_
  · intro a b
    obtain ⟨i,rfl⟩ := (centerClassification h n).surjective a
    obtain ⟨j,rfl⟩ := (centerClassification h n).surjective b
    apply (div_left_inj' (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card G ≠ 0) :
      (Fintype.card G : ℂ) ≠ 0)).mp
    rw [eq, eq, sMatrix_div_card_label, sMatrix_div_card_label, e.entry]
  · intro a
    obtain ⟨i,rfl⟩ := (centerClassification h n).surjective a
    rw [eq, twistScalar_label, twistScalar_label, e.twist]

theorem center_labels (i : SimpleLabel ω) :
    (e.center h n t m).labels (centerClassification h n i) = centerClassification t m (e.labels i) := by
  change centerClassification t m (e.labels ((centerClassification h n).symm
    (centerClassification h n i))) = _
  rw [Equiv.symm_apply_apply]

/-- The same modular data on the two categories of right modules. -/
def rep : ModularDataEquiv ℂ (repRibbon h n) (repRibbon t m) :=
  ((centerData h n).symm.trans (e.center h n t m)).trans (centerData t m)

include h n t m in
/-- Label dimensions are recovered from the vacuum row. -/
theorem dimension (i : SimpleLabel ω) : labelDimension i = labelDimension (e.labels i) := by
  rw [← ribbonSimpleDimension_label h n, ← ribbonSimpleDimension_label t m, ← e.center_labels h n t m]
  exact (e.center h n t m).toSMatrixEquiv.dimension _

/-- The multiplicities of the induced right modules agree under this label permutation. -/
theorem multiplicity (i j l : SimpleLabel ω) :
    fusionMultiplicity ℂ (labelModule h n i) (labelModule h n j) (labelModule h n l) =
    fusionMultiplicity ℂ (labelModule t m (e.labels i)) (labelModule t m (e.labels j))
      (labelModule t m (e.labels l)) := by
  rw [← centerMultiplicity_label, ← centerMultiplicity_label,
    ← e.center_labels h n t m, ← e.center_labels h n t m, ← e.center_labels h n t m]
  exact ((e.center h n t m).toSMatrixEquiv.rules (centerRibbon_modular h)).multiplicity _ _ _

include h n t m in
theorem fusionSum_eq [Fintype (SimpleLabel ω)] [Fintype (SimpleLabel η)] (i j l : SimpleLabel ω) :
    fusionSum i j l = fusionSum (e.labels i) (e.labels j) (e.labels l) := by
  rw [← fusionMultiplicity_label h n, ← fusionMultiplicity_label t m, e.multiplicity]

end LabelDataEquiv
end CatLib.TwistedDouble
