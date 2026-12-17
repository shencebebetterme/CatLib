/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:23:33 +08:00
-/
module

public import CatLib.HopfAlgebra.PrimeDimension
public import CatLib.HopfAlgebra.Functions.GroupAlgebra

/-! # The cyclic group algebra conclusion over a splitting field

Commutativity of the dual makes its character group have the full dimension
over an algebraically closed field. Characters of the dual are precisely
evaluations at group-like elements of the original Hopf algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDimension
open Module WithConv MonoidAlgebra
open scoped RingTheory.LinearMap CatLib.FiniteFunctions
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [CharZero k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

theorem nontrivial_groupLike_of_dual_commute (hp : (finrank k H).Prime)
    (comm : ∀ a b : D, Commute a b) : Nontrivial (GroupLike k H) := by
  let := finite_groupLike k H
  apply (Finite.one_lt_card_iff_nontrivial (α := GroupLike k H)).mp
  rw [FiniteFunctions.card_groupLike_of_dual_commute k H comm]
  exact hp.one_lt

end CatLib.PrimeDimension

