/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:53:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.PairTwistLegs

/-! # A normalized bialgebra twist from two commuting Hopf images
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "B" => H ⊗[k] H
open TensorLeg TensorProduct
variable {K : Type*} [Ring K] [Bialgebra k K]
  (i j : H →ₐc[k] K) (q : QuasitriangularStructure k H)
local notation "M" => Algebra.TensorProduct.map i.toAlgHom j.toAlgHom
local notation "δ₀" => Bialgebra.comulAlgHom k K

/-- Put the two legs of the R-matrix in the two indicated subalgebras. -/
def pairTwist : (K ⊗[k] K)ˣ := onUnits (M) q.R

local notation "J" => pairTwist i j q

theorem pairTwist_val : (J).val = (M) q.R.val := rfl

theorem pairTwist_inv : ((J)⁻¹).val = (M) (q.R⁻¹).val := rfl

variable (hc : ∀ x y, Commute (i x) (j y))
include hc

theorem pair_commute (t u : B) :
    firstTwo ((M) t) * lastTwo ((M) u) = lastTwo ((M) u) * firstTwo ((M) t) := by
  induction t with
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | tmul x y =>
    induction u with
    | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
    | tmul z w =>
      change (i x ⊗ₜ[k] (j y ⊗ₜ[k] (1 : K))) * (1 ⊗ₜ[k] (i z ⊗ₜ[k] j w)) =
        (1 ⊗ₜ[k] (i z ⊗ₜ[k] j w)) * (i x ⊗ₜ[k] (j y ⊗ₜ[k] 1))
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, (hc z y).eq]

theorem pairTwist_cocycle :
    deltaLast (δ₀) (J).val * lastTwo (J).val =
      deltaFirst (δ₀) (J).val * firstTwo (J).val := by
  rw [pairTwist_val, pair_deltaLast_R, pair_deltaFirst_R, mul_assoc, mul_assoc, pair_commute i j hc]

/-- The twist equation follows from both hexagons and the commutation
of the two actions in the overlapping middle leg. -/
theorem pairTwist_isTwist : IsBialgebraTwist k (J) where
  counit_left := (pair_first i j q.R.val).trans (by rw [q.counitFirst_R, map_one])
  counit_right := (pair_last i j q.R.val).trans (by rw [q.counitLast_R, map_one])
  cocycle := by
    refine (pairTwist_cocycle i j q hc).trans ?_
    rw [← assoc_pair_one]
    exact (map_mul (Algebra.TensorProduct.assoc k k k K K K) _ _).symm

end CatLib.QuasitriangularStructure
