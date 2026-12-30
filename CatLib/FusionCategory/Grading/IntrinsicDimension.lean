/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:31:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CategoricalDimension
public import CatLib.FusionCategory.Grading.DimensionDescent
public import CatLib.FusionCategory.Sphericalization.BalancedDimensions
public import CatLib.FusionCategory.Center.BraidedDimensionSquare

/-! # Intrinsic dimensions of faithfully graded complex fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter BalancedCover
open SphericalCover (signedSimpleEquiv signedRepIso fourthSquare coverAbelian)
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] neutralFusionCategory BalancedCover.forgetMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {G : Type*} [Group G] [Fintype G] {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (γ : FusionGrading ℂ C G)
local notation "B" => γ.Component 1

/-- Each simple has two signed lifts to the canonical sphericalization;
their squared norms are those of its underlying simple. This proves the
grading dimension identity even without specifying a pivot on C. -/
theorem categoricalDim_complex (faith : γ.IsFaithful)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep) :
    categoricalDimOfIso ℂ s = (Fintype.card G : ℂ) * categoricalDimOfIso ℂ t :=
  γ.categoricalDim_eq_card_mul_neutral faith s t

attribute [local instance] centerRigid FusionCategory.center fusionCategory_center

/-- The general complex center identity of 8.23.12 reduces to the intrinsic
center-square theorem for C and its neutral part. -/
theorem centerCategoricalDim_of_squares (faith : γ.IsFaithful)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep)
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center B), i.rep ≅ (doubleDual (Center B)).obj i.rep)
    (hs : categoricalDimOfIso ℂ sc = (categoricalDimOfIso ℂ s)^2)
    (ht : categoricalDimOfIso ℂ tc = (categoricalDimOfIso ℂ t)^2) :
    categoricalDimOfIso ℂ sc = (Fintype.card G : ℂ)^2 * categoricalDimOfIso ℂ tc := by
  rw [hs,ht, γ.categoricalDim_complex faith s t, mul_pow]

/-- Specialization of the graded center formula to braided categories. -/
theorem centerCategoricalDim_of_braided [BraidedCategory C] (faith : γ.IsFaithful)
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center B), i.rep ≅ (doubleDual (Center B)).obj i.rep) :
    categoricalDimOfIso ℂ sc = (Fintype.card G : ℂ)^2 * categoricalDimOfIso ℂ tc :=
  γ.centerCategoricalDim_of_faithful faith sc tc

end CatLib.FusionGrading
