/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:59:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Drinfeld
public import CatLib.HopfAlgebra.IntegralPairingNakayama
public import CatLib.HopfAlgebra.QuantumDouble.AntipodeOrder

/-! # Twisted powers on grouplikes and characters -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

theorem shift_groupLike {x : H} (h : IsGroupLikeElem k x) : shift k H x = x := by
  have e := congrArg (shift k H) h.antipode_antipode
  simpa [shift_apply] using e.symm

theorem groupLike_power {x : H} (h : IsGroupLikeElem k x) (n : ℕ) :
    (power k H n).ofConv x = x ^ n := by
  induction n with
  | zero => rw [power_zero, h.counit_eq_one, one_smul, pow_zero]
  | succ n ih =>
    rw [power, LinearMap.convMul_apply, h.comul_eq_tmul_self]
    change x * shift k H ((power k H n).ofConv x) = _
    rw [ih, shift_groupLike k H h.pow, pow_succ']

theorem power_at_one (n : ℕ) : (power k H n).ofConv 1 = 1 :=
  (groupLike_power k H (x := 1) .one n).trans (one_pow _)

theorem shift_character (a : H →ₐ[k] k) (x : H) : a (shift k H x) = a x := by
  simpa only [shift_apply, HasBijectiveAntipode.antipode_inverse] using
    (IntegralPairing.character_antipode_sq k H a (shift k H x)).symm

theorem character_power (a : H →ₐ[k] k) (n : ℕ) (x : H) :
    a ((power k H n).ofConv x) = (toConv a.toLinearMap ^ n).ofConv x := by
  induction n generalizing x with
  | zero =>
    rw [power_zero, map_smul, map_one, pow_zero, smul_eq_mul, mul_one]
    rfl
  | succ n ih =>
    rw [power_succ k H n (ℛ k x), pow_succ', (ℛ k x).convMul_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, shift_character, ih]; rfl

theorem power_counit (n : ℕ) (x : H) :
    counit (R := k) ((power k H n).ofConv x) = counit (R := k) x := by
  have h := character_power k H (Bialgebra.counitAlgHom k H) n x
  rw [show toConv (Bialgebra.counitAlgHom k H).toLinearMap = 1 from rfl, one_pow] at h
  exact h

theorem groupLike_dvd (x : GroupLike k H) : orderOf x ∣ exponent k H := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply GroupLike.val_injective
  rw [GroupLike.val_pow, ← groupLike_power k H x.isGroupLikeElem_val, power_exponent,
    LinearMap.convOne_apply, x.isGroupLikeElem_val.counit_eq_one, map_one, GroupLike.val_one]

theorem dual_dvd (p : GroupLike k D) : orderOf p ∣ exponent k H := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply GroupLike.val_injective
  rw [GroupLike.val_pow, GroupLike.val_one]
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  have h := character_power k H (characterAlgHom k H p) (exponent k H) x
  rw [power_exponent, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one,
    map_smul, map_one, smul_eq_mul, mul_one] at h
  exact h.symm

end CatLib.HopfExponent
