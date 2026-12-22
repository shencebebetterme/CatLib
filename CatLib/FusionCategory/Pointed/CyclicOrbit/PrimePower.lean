/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:40:41 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Reflection
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Dihedral
public import CatLib.GroupTheory.GeneralizedDihedral
public import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Brauer–Picard groups for odd prime-power dihedral groups -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec DoubleTriple
open TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} [NeZero n]
local notation "D" => DihedralGroup n
local notation "h₀" => trivialTwist k (DihedralGroup n)
local notation "S₀" => canonicalCopy (𝕜 := k) (DihedralGroup n)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k (DihedralGroup n)))
local notation "O" => representationOrbit (𝕜 := k) (DihedralGroup n)

open DihedralGroup
local notation "Stab" => MulAction.stabilizer (A) (Subtype.val (S₀))

variable (odd : Odd n) (pp : IsPrimePow n)
include odd pp

theorem index_two : (Stab).index = 2 := by
  refine (S₀).property.stabilizer_index.trans ((orbit_card k odd pp.ne_one).trans ?_)
  rw [isPrimePow_iff_card_primeFactors_eq_one.mp pp,pow_one]

theorem outside (a : A) (h : a ∉ Stab) : a^2 = 1 := by
  have nz : r (1 : ZMod n) ≠ 1 := by
    intro e
    exact pp.ne_one (orderOf_r_one.symm.trans (orderOf_eq_one_iff.mpr e))
  have hit := realize k (U := rotations n) (W := ⊥) (inf_bot_eq _) (sup_bot_eq _)
  exact reflection (rotations n) (multiplier k odd) (r 1) nz rfl (inner odd)
    (index_two k odd pp) hit a h

/-- Nikshych–Riepel, Remark 11.7. The action of the order-two
complement on the quotient of units is inversion. -/
theorem prime_power :
    Nonempty (GeneralizedDihedral ((ZMod n)ˣ ⧸ Signs n) ≃* (A)) :=
  GeneralizedDihedral.exists_iso (index_two k odd pp) (stabilizer k odd) (outside k odd pp)

end CatLib.Dihedral