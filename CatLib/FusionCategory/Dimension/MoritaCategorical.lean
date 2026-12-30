/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:59:21 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Dimension.MoritaConsequences
public import CatLib.TensorCategory.Module.ExactCenterMorita
public import CatLib.FusionCategory.Center.EquivalentDimensions
public import Mathlib.Algebra.CharP.Two
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Center.BraidedDimensionSquare

/-! # Categorical dimensions of Morita partners (EGNO 9.3.9) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
universe u v w m

/-- Semisimplicity of the Drinfeld center passes to all Morita partners. -/
theorem AreCategoricallyMoritaEquivalent.center_isFusion_iff
    {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (h : AreCategoricallyMoritaEquivalent.{w,m} k C D) :
    IsFusionCategory k (Center C) ↔ IsFusionCategory k (Center D) := by
  obtain ⟨E⟩ := h.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
  let := CentralEnd.finiteTensor k C
  let := CentralEnd.finiteTensor k D
  exact FiniteTensorCategory.isFusion_iff_of_equivalence k k E.equiv

variable {k : Type*} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [FusionCategory k C] [FusionCategory k D]

/-- The square of the intrinsic dimension is a Morita invariant without
a characteristic restriction or any choice of pivotal structure. -/
theorem AreCategoricallyMoritaEquivalent.intrinsicDim_sq
    (h : AreCategoricallyMoritaEquivalent.{w,m} k C D) :
    TensorCategory.globalDim k C ^ 2 = TensorCategory.globalDim k D ^ 2 := by
  obtain ⟨E⟩ := h.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
  exact intrinsicDim_sq_of_centerEquivalence k E.equiv

/-- Vanishing of global dimension is Morita invariant, including in
positive characteristic. -/
theorem AreCategoricallyMoritaEquivalent.intrinsicDim_ne_zero_iff
    (h : AreCategoricallyMoritaEquivalent.{w,m} k C D) :
    TensorCategory.globalDim k C ≠ 0 ↔ TensorCategory.globalDim k D ≠ 0 := by
  rw [← fusionCategory_center_iff, ← fusionCategory_center_iff]
  exact h.center_isFusion_iff

/-- In characteristic two there is no sign ambiguity in the square formula. -/
theorem AreCategoricallyMoritaEquivalent.intrinsicDim_char_two [CharP k 2]
    (h : AreCategoricallyMoritaEquivalent.{w,m} k C D) :
    TensorCategory.globalDim k C = TensorCategory.globalDim k D :=
  CharTwo.sq_inj.mp h.intrinsicDim_sq

variable [CharZero k]
attribute [local instance] FusionCategory.center fusionCategory_center

/-- A tensor equivalence of centers suffices, even if it does not
respect their braidings. -/
theorem FusionCenter.intrinsicDim_eq_of_centerEquivalence
    (e : Center C ≌ Center D) [e.functor.Monoidal] [e.functor.Linear k] :
    TensorCategory.globalDim k C = TensorCategory.globalDim k D :=
  FusionCategory.intrinsicDim_eq_of_sq_eq (intrinsicDim_sq_of_centerEquivalence k e)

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
    TensorCategory.globalDim k C = TensorCategory.globalDim k D :=
  FusionCategory.intrinsicDim_eq_of_sq_eq h.intrinsicDim_sq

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
