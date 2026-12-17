/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:59:21 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Dimension.MoritaConsequences
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Center.BraidedDimensionSquare

/-! # Categorical dimensions of Morita partners (EGNO 9.3.9) -/

@[expose] public section
noncomputable section
namespace CatLib.AreCategoricallyMoritaEquivalent
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid FusionCategory.center fusionCategory_center
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [FusionCategory k C] [FusionCategory k D]
  (h : AreCategoricallyMoritaEquivalent.{w,v} k C D)
  (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
  (t : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep)

set_option maxHeartbeats 1200000 in
include h in
/-- The Morita center equivalence preserves intrinsic dimensions, including when no
pivotal structure has been chosen on either category. -/
theorem center_categoricalDim
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center D), i.rep ≅ (doubleDual (Center D)).obj i.rep) :
    categoricalDimOfIso k sc = categoricalDimOfIso k tc := by
  obtain ⟨E⟩ := h.equivalentCenters.nonempty_linearBraidedEquivalence
  exact categoricalDimOfIso_equivalence (C := Center C) (D := Center D) k sc tc E.equiv

include h in
/-- The last step of EGNO's proof. The two applications of (9.8) suffice because the
intrinsic dimensions are totally positive. -/
theorem categoricalDim_of_center_squares
    {sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep}
    {tc : ∀ i : SimpleClass (Center D), i.rep ≅ (doubleDual (Center D)).obj i.rep}
    (hs : categoricalDimOfIso k sc = (categoricalDimOfIso k s)^2)
    (ht : categoricalDimOfIso k tc = (categoricalDimOfIso k t)^2) :
    categoricalDimOfIso k s = categoricalDimOfIso k t :=
  categoricalDimOfIso_eq_of_sq_eq k s t (hs.symm.trans ((h.center_categoricalDim _ _).trans ht))

include h in
/-- Morita partners admitting pivotal structures have the same categorical dimension.
The two pivots need not be compatible or spherical. -/
theorem categoricalDim_of_pivotal (p : PivotalStructure C) (q : PivotalStructure D) :
    categoricalDimOfIso k s = categoricalDimOfIso k t := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  let := SimpleClass.fintype k (Center C)
  let := SimpleClass.fintype k (Center D)
  exact h.categoricalDim_of_center_squares s t (pivotal_center_dimension_square k p s (simpleDoubleDualIso k))
    (pivotal_center_dimension_square k q t (simpleDoubleDualIso k))

section Braided
variable {A : Type u} [Category.{v} A] {B : Type*} [Category* B] [BraidedFusionCategory k A] [BraidedFusionCategory k B]
/-- The same conclusion holds for braided Morita partners independently of pivotality. -/
theorem categoricalDim_of_braided (e : AreCategoricallyMoritaEquivalent.{w,v} k A B)
    (a : ∀ i : SimpleClass A, i.rep ≅ (doubleDual A).obj i.rep)
    (b : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep) : categoricalDimOfIso k a = categoricalDimOfIso k b := by
  let := SimpleClass.fintype k A
  let := SimpleClass.fintype k B
  let := SimpleClass.fintype k (Center A)
  let := SimpleClass.fintype k (Center B)
  exact e.categoricalDim_of_center_squares a b (braided_center_dimension_square a (simpleDoubleDualIso k))
    (braided_center_dimension_square b (simpleDoubleDualIso k))

end Braided
end CatLib.AreCategoricallyMoritaEquivalent
