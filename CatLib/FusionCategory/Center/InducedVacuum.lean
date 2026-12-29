/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:14:36 +08:00
-/
module

public import CatLib.FusionCategory.Center.PerronOrbit
public import CatLib.Modular.OrbitConstant

/-! # The invariant vector of the induced unit

The induced vacuum gives the second vector in the constant-coefficient
estimate of Palcoux, *Grothendieck rings of rank 5*, Lemma 5.3.
Its square norm is the rank, including in the noncommutative case.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory IntermediateField FusionCenter InducedUnit
  CharacterProjector CongruenceProjection
open scoped Classical MatrixGroups IntermediateField
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "I" => SimpleClass C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "D" => (∑ a : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep a) ^ 2)
local notation "σ" => dimensionFieldLift C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "unit" => (fusionUnitClass (C := Center C) ℂ)
local notation "X" => pivotalLabels p hs
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => characterLabel p hs

/-- Coordinates of the induced unit in the simple basis of the center. -/
def inducedVacuum : EuclideanSpace ℂ L :=
  WithLp.toLp 2 (fun i => (Restriction.vacuum i:ℂ))

local notation "w" => inducedVacuum (C:=C)

theorem inducedVacuum_norm : ‖w‖^2 = (Fintype.card I:ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i : L, ‖(Restriction.vacuum i:ℂ)‖^2) = _
  simp only [Complex.norm_natCast, sq]
  have h := Restriction.vacuum_norm (C:=C)
  rw [Nat.card_eq_fintype_card] at h
  exact_mod_cast h

theorem inducedVacuum_pivotal (g : G) : w (X g) = 1 := by
  change (Restriction.vacuum (X g) : ℂ) = _
  rw [pivotalLabels_vacuum, Nat.cast_one]

variable {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N:=N)
      (fun i => (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) i)⁻¹)
      (centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs)))
local notation "ζ" => ZMod.stdAddChar (1:ZMod N)
local notation "s" => inversion (ZMod N)

omit [NeZero N] in
theorem inducedVacuum_inversion : M.action s w = w := by
  ext b
  rw [action_coordinate]
  refine Eq.trans ?_ (Restriction.s_fixed p hs (r) (centerBraidingTwist_induced p) b)
  apply Finset.sum_congr rfl
  intro i _
  rw [M.inversion_coord, show S i b = S b i from congrArg (· / _) (sMatrix_swap (r) i b), mul_comm]
  rfl

omit [NeZero N] in
theorem inducedVacuum_upper : M.action (upper 2) w = w := by
  ext b
  have nz : T b ≠ 0 :=
    (twistScalar_isOfFinOrder ℂ (r) b (Vafa.simpleTwist_isOfFinOrder ℂ (r) b)).isUnit.ne_zero
  have hb : (T b)⁻¹ * w b = w b := by
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel_left₀ nz]
    exact (Restriction.twist_fixed p (r) (centerBraidingTwist_induced p) b).symm
  simpa only [Nat.cast_ofNat, sq, mul_assoc, hb] using upper_coord_pow M 2 w b

end CatLib.IntrinsicSphericalization
