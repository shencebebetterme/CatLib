/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:23:18 +08:00
-/
module

public import CatLib.Models.SlTwo.Fibonacci
public import CatLib.FusionCategory.NearIntegral.Fibonacci

/-! # The braided equivalence in Dong–Schopieray, Proposition 4.10 -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
include h

/-- The target is the full adjoint subcategory of a Galois-conjugate
level-three SU(2) model, with the induced braiding. -/
theorem adjoint_of_irrational (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    SlTwo.SU2.EquivalentAtFive C := by
  have ne : fusionUnitClass ℂ ≠ ρ := by
    obtain ⟨S,mem⟩ := h
    exact (mem _).mp S.unit
  obtain ⟨e⟩ := h.fibonacci_square irr
  exact SlTwo.SU2.equivalentAtFive_of_fibonacci
    (Fibonacci.Split.numbering ρ ne (fun _ hi => h.ordinary_unit irr hi))
    (h.irrational_dimension irr) (Fibonacci.Split.ofIso e)

/-- Proposition 4.10, stated with categorical dimension as in the paper. -/
theorem adjoint_of_categorical (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (irr : ∀ n : ℤ, categoricalDimOfIso ℂ e ≠ n) :
    SlTwo.SU2.EquivalentAtFive C := by
  apply h.adjoint_of_irrational
  exact fun int => (not_exists.mpr irr) ((h.weak_iff_categorical e).mp int)

end CatLib.IsNearIntegralAt
