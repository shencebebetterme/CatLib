/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:55:15 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.UnitExtensions
public import CatLib.TensorCategory.DavydovYetter.FirstCohomology
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Vanishing of tensor derivations without semisimplicity
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [CharZero k] {C D : Type*} [Category* C] [Category* D]
  [FiniteMultitensorCategory k C] [FiniteTensorCategory k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [PreservesFiniteColimits F]

open Functor.LaxMonoidal

/-- The first coboundary in tensorator coordinates is injective. -/
theorem d₁_injective : Function.Injective (d₁ F k) := by
  let := ModuleCat.subsingleton_of_isZero (finite_first_vanishing k F)
  let := (derivationCohomologyEquiv k (HopfDouble.finiteRelative k F)).injective.subsingleton
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : LinearMap.ker (d₁ F k)) 0)

/-- FGS Remark 4.9. Every tensor derivation is zero. -/
theorem derivation_eq_zero (a : F ⟶ F)
    (h : ∀ X Y, (a.app X ▷ F.obj Y + F.obj X ◁ a.app Y) ≫ μ F X Y =
      μ F X Y ≫ a.app (X ⊗ Y)) : a = 0 := by
  apply d₁_injective k F
  rw [map_zero]
  ext X Y
  rw [d₁_app, h, sub_self]
  rfl

end CatLib.DavydovYetter.Bar
