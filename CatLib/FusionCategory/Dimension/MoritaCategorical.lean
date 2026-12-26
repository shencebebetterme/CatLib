/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:59:21 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Dimension.MoritaConsequences
public import CatLib.TensorCategory.Module.ExactCenterMorita
public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Center.BraidedDimensionSquare

/-! # Categorical dimensions of Morita partners (EGNO 9.3.9) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid FusionCategory.center fusionCategory_center
set_option backward.isDefEq.respectTransparency false
universe u v w m
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [FusionCategory k C] [FusionCategory k D]

/-- A tensor equivalence of centers suffices, even if it does not
respect their braidings. -/
theorem FusionCenter.intrinsicDim_eq_of_centerEquivalence
    (e : Center C ≌ Center D) [e.functor.Monoidal] [e.functor.Linear k] :
    FusionCategory.intrinsicDim k C = FusionCategory.intrinsicDim k D := by
  apply FusionCategory.intrinsicDim_eq_of_sq_eq
  rw [← FusionCategory.intrinsicDim_center, ← FusionCategory.intrinsicDim_center]
  exact FusionCategory.intrinsicDim_equivalence (k := k) (C := Center C) (D := Center D) e

namespace AreCategoricallyMoritaEquivalent
variable (h : AreCategoricallyMoritaEquivalent.{w,m} k C D)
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
  obtain ⟨E⟩ := h.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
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
/-- EGNO 9.3.9 without choices of simple-object comparisons. -/
theorem intrinsicDim :
    FusionCategory.intrinsicDim k C = FusionCategory.intrinsicDim k D := by
  obtain ⟨e⟩ := h.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
  exact intrinsicDim_eq_of_centerEquivalence (k := k) (C := C) (D := D) e.equiv

include h in
/-- EGNO 9.3.9 evaluated at any comparisons with the double dual. -/
theorem categoricalDim : categoricalDimOfIso k s = categoricalDimOfIso k t := by
  rw [← FusionCategory.intrinsicDim_eq k C s, ← FusionCategory.intrinsicDim_eq k D t]
  exact h.intrinsicDim

-- Preserve the named pivot arguments for existing callers.
set_option linter.unusedVariables false in
include h in
/-- Specialization to Morita partners equipped with arbitrary pivots. -/
theorem categoricalDim_of_pivotal (p : PivotalStructure C) (q : PivotalStructure D) :
    categoricalDimOfIso k s = categoricalDimOfIso k t :=
  h.categoricalDim s t

section Braided
variable {A : Type u} [Category.{v} A] {B : Type*} [Category* B] [BraidedFusionCategory k A] [BraidedFusionCategory k B]
/-- The same conclusion holds for braided Morita partners independently of pivotality. -/
theorem categoricalDim_of_braided (e : AreCategoricallyMoritaEquivalent.{w,m} k A B)
    (a : ∀ i : SimpleClass A, i.rep ≅ (doubleDual A).obj i.rep)
    (b : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep) : categoricalDimOfIso k a = categoricalDimOfIso k b :=
  e.categoricalDim a b

end Braided
end AreCategoricallyMoritaEquivalent
end CatLib
