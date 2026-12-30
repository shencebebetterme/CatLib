/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:09:44 +08:00
-/
module

public import CatLib.GroupTheory.CohomologyCard
public import Mathlib.GroupTheory.OrderOfElement

/-! # Coprime vanishing for arbitrary coefficient actions -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory
universe u

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- The order of the coefficient module annihilates its cohomology,
in every degree and for every action. -/
theorem coefficientCard_smul_id (n : ℕ) :
    Nat.card A • 𝟙 (groupCohomology A n) = 0 := by
  have h : Nat.card A • 𝟙 A = 0 := by
    ext x
    exact card_nsmul_eq_zero'
  let F := groupCohomology.functor k G n
  have w := congrArg F.map h
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at w
  exact w

/-- Positive cohomology of a finite group vanishes when the acting
group and the module have coprime orders. -/
theorem cohomology_isZero_of_coprime [Finite G]
    (cop : Nat.Coprime (Nat.card G) (Nat.card A)) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 1)) := by
  obtain ⟨u,v,h⟩ := cop.isCoprime
  apply (Limits.IsZero.iff_id_eq_zero _).mpr
  rw [← one_zsmul (𝟙 _), ← h, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
    cohomologyCard_smul_id,coefficientCard_smul_id,smul_zero,smul_zero,zero_add]

end CatLib
