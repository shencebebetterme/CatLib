/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:31:06 +08:00
-/
module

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
    categoricalDimOfIso ℂ s = (Fintype.card G : ℂ) * categoricalDimOfIso ℂ t := by
  let := SimpleClass.fintype ℂ (BalancedCover.Cover C)
  let j := BalancedCover.comparison (C := C)
  let F := SphericalCover.forget (fourthSquare j)
  let : Abelian (SphericalCover (fourthSquare j)) := coverAbelian j
  let := (BalancedCover.forgetExact C).1
  have : (SphericalCover.forget (fourthSquare j)).PreservesMonomorphisms := inferInstanceAs F.PreservesMonomorphisms
  let e : Bool × SimpleClass C ≃ SimpleClass (BalancedCover.Cover C) := signedSimpleEquiv j
  let label (a : SimpleClass (BalancedCover.Cover C)) := (e.symm a).2
  have liftIso (a : SimpleClass (BalancedCover.Cover C)) : F.obj a.rep ≅ (label a).rep := by
    apply Classical.choice
    obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective a
    refine ⟨?_⟩
    simp only [label, e.symm_apply_apply]
    exact F.mapIso (signedRepIso j b i)
  exact γ.categoricalDim_of_pivotalCover F label liftIso e (fun _ _ => by simp [label])
    (by norm_num) faith (BalancedCover.coverPivotal C) s t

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

/-- For a braided complex fusion category both center squares are known:
the neutral subcategory inherits the ambient braiding. -/
theorem centerCategoricalDim_of_braided [BraidedCategory C] (faith : γ.IsFaithful)
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center B), i.rep ≅ (doubleDual (Center B)).obj i.rep) :
    categoricalDimOfIso ℂ sc = (Fintype.card G : ℂ)^2 * categoricalDimOfIso ℂ tc := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := BraidedFusionCategory.ofExisting ℂ B
  let := SimpleClass.fintype ℂ B
  let := SimpleClass.fintype ℂ (Center C)
  let := SimpleClass.fintype ℂ (Center B)
  let s := simpleDoubleDualIso (C := C) ℂ
  let t := simpleDoubleDualIso (C := B) ℂ
  exact γ.centerCategoricalDim_of_squares faith s t sc tc
    (braided_center_dimension_square (C := C) (k := ℂ) s sc)
    (braided_center_dimension_square (C := B) (k := ℂ) t tc)

end CatLib.FusionGrading

