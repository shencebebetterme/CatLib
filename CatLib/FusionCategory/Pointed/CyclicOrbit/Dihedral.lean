/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:21:41 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Odd
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Sequence
public import CatLib.GroupTheory.ScalarTransfer
public import CatLib.GroupTheory.RootableUnits
public import CatLib.GroupTheory.Dihedral.Outer

/-! # The Brauer–Picard exact sequence of an odd dihedral group -/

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
local notation "ρ" => MulAction.toPermHom (A) (O)
local notation "B" => SquareAction.Bits (Finset.card (Nat.primeFactors n))

omit [CharZero k] in
theorem multiplier (odd : Odd n) : Subsingleton (ScalarH2 (D) kˣ) := by
  let := rootableByUnitsOfIsAlgClosed k
  let K := Subgroup.zpowers (sr (0 : ZMod n))
  apply ScalarCocycle.coprime_indices (rotations n) K
  have a : (rotations n).index = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (NeZero.pos n)
    exact (congrArg ((rotations n).index * ·) card_rotations.symm).trans
      ((rotations n).index_mul_card.trans nat_card)
  have b : K.index = n := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have e : Nat.card K = 2 := (Nat.card_zpowers _).trans (orderOf_sr _)
    exact (congrArg (· * K.index) e.symm).trans (K.card_mul_index.trans nat_card)
  rw [a,b]
  exact odd.coprime_two_left

/-- Corollary 11.2. -/
def stabilizer (odd : Odd n) : (ZMod n)ˣ ⧸ Signs n ≃* Stab :=
  (outerEquiv odd).trans (outerStabilizer k (multiplier k odd))

variable (odd : Odd n) (ne : n ≠ 1)
include odd ne

/-- Remark 11.4, identifying the point stabilizer with the kernel on the entire orbit. -/
theorem kernel : (ρ).ker = (Stab) :=
  cyclic_kernel k (rotations n) (maximal odd ne)

/-- Lemma 11.5. -/
theorem image : Nonempty ((ρ).range ≃* B) :=
  cyclic_image k (rotations n) (maximal odd ne) (orbit_card k odd ne)

/-- Corollary 11.6, equation (46). -/
theorem exact_sequence :
    ∃ i : ((ZMod n)ˣ ⧸ Signs n) →* A, ∃ p : (A) →* B,
      Function.Injective i ∧ i.range = p.ker ∧ Function.Surjective p ∧ p.ker = (Stab) :=
  cyclic_sequence k (rotations n) (maximal odd ne) (orbit_card k odd ne) (stabilizer k odd)

end CatLib.Dihedral