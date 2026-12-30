/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:58:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeOrbit

/-! # No elementary abelian two-group quotient with five lines

The single nonlinear simple must account for all four nonidentity
lines. This violates the general orbit bound for an involutory action.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {D : Type*} [Category* D] [FusionCategory ℂ D]

/-- In an equivariantization with the given ranks the action on nontrivial
lines cannot have exponent two. In particular the acting group is not Klein. -/
theorem no_klein_quotient (rank : Fintype.card (SimpleClass C) = 5)
    (unitOrder : Nat.card (Skeleton C)ˣ = 4) {H : Type*} [Group H] [Fintype H]
    (invol : ∀ h : H, h * h = 1) [CategoricalGroupAction H D] [TensorGroupAction ℂ H D]
    (card : Nat.card (Skeleton D)ˣ = 5) (E : C ≌ EquivariantObject H D)
    [E.functor.Monoidal] : False := by
  obtain ⟨g,X,_,moved⟩ := EquivariantObject.exists_moved_square_of_card
    (by rw [card]; decide) (by rw [unitOrder,card]; decide)
    (by rw [rank,unitOrder,card]; decide) E
  exact moved ⟨(mulIso D g g ≪≫ eqToIso (by rw [invol g]) ≪≫ oneIso H D).app X⟩

end CatLib.RankFive
