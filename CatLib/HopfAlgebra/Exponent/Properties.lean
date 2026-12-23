/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:39:49 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Double
public import CatLib.HopfAlgebra.QuasiExponent.Tensor

/-! # Ordinary exponents of duals, tensor products, opposites and doubles -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

section
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] dualHopfAlgebra
local instance finiteDualSpace : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm

theorem dual : exponent k (D) = exponent k H := by
  apply Nat.dvd_antisymm
  · rw [test]
    intro f
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    rw [QuasiExponent.transpose_power,QuasiExponent.transpose_power,(test k H _).mp dvd_rfl]
  · rw [test]
    intro x
    refine (bidual k H).injective (WithConv.ext (LinearMap.ext fun f => ?_))
    rw [bidual_apply,bidual_apply,← QuasiExponent.transpose_power,← QuasiExponent.transpose_power,
      (test k (D) _).mp dvd_rfl]
end

variable (A : Type u) [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
theorem tensor : exponent k (H ⊗[k] A) = Nat.lcm (exponent k H) (exponent k A) := by
  have : Nontrivial H := Bialgebra.nontrivial k
  have : Nontrivial A := Bialgebra.nontrivial k
  apply Nat.dvd_antisymm
  · rw [dvd_iff,← WithConv.ofConv_injective.eq_iff]
    change _ = (power k (H ⊗[k] A) 0).ofConv
    apply TensorProduct.ext'
    intro x y
    rw [QuasiExponent.power_tmul,QuasiExponent.power_tmul,
      (test k H _).mp (Nat.dvd_lcm_left _ _),(test k A _).mp (Nat.dvd_lcm_right _ _)]
  · have h := (test k (H ⊗[k] A) _).mp dvd_rfl
    apply Nat.lcm_dvd
    · rw [test]
      intro x
      have e := h (x ⊗ₜ[k] 1)
      rw [QuasiExponent.power_tmul,QuasiExponent.power_tmul,power_at_one,power_at_one] at e
      apply Module.Flat.tensorProduct_mk_injective k H A
      simpa using congrArg (TensorProduct.comm k H A) e
    · rw [test]
      intro y
      have e := h (1 ⊗ₜ[k] y)
      rw [QuasiExponent.power_tmul,QuasiExponent.power_tmul,power_at_one,power_at_one] at e
      exact Module.Flat.tensorProduct_mk_injective k A H e

open CategoryTheory FiniteModuleRep

local instance hopfOp : HopfAlgebra k Hᵐᵒᵖ := MulOpposite.hopfAlgebra (finite_antipode_bijective k H)
local instance finiteOp : FiniteDimensional k Hᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := H))

theorem opposite : exponent k Hᵐᵒᵖ = exponent k H :=
  (QuasiExponent.reverse_exponent k H (oppositeEquivalence (finite_antipode_bijective k H)).inverse).symm

local instance hopfCo : HopfAlgebra k (Coopposite H) := Coopposite.hopfAlgebra (finite_antipode_bijective k H)
local instance finiteCo : FiniteDimensional k (Coopposite H) := Module.Finite.equiv (Coopposite.equiv k H)

theorem coopposite : exponent k (Coopposite H) = exponent k H :=
  (QuasiExponent.reverse_exponent k H (cooppositeEquivalence k H).inverse).symm

theorem two_iff_shift : exponent k H ∣ 2 ↔ (shift k H).toLinearMap = antipode k := by
  rw [dvd_iff,show power k H 2 = _ from power.eq_2 k H 1,power_one]
  change toConv LinearMap.id * toConv (shift k H).toLinearMap = 1 ↔ _
  refine ⟨fun h => eq_antipode_of_id_convMul_eq_one h,fun h => ?_⟩
  rw [h]
  exact LinearMap.id_mul_antipode

theorem two_iff : exponent k H ∣ 2 ↔ antipode k (A := H) = LinearMap.id := by
  rw [two_iff_shift]
  constructor
  · intro e
    have h := congrArg ((shift k H).convPostcomp (C := H))
      (LinearMap.antipode_mul_id (R := k) (C := H))
    rw [map_mul,map_one] at h
    change toConv ((shift k H).toLinearMap ∘ₗ antipode k) * toConv (shift k H).toLinearMap = 1 at h
    rw [e] at h
    have sq := toConv_injective (left_inv_eq_right_inv h
      (LinearMap.antipode_mul_id (R := k) (C := H)))
    apply LinearMap.ext
    intro x
    have t := LinearMap.congr_fun sq (shift k H x)
    rw [LinearMap.comp_apply,shift_apply,HasBijectiveAntipode.antipode_inverse,
      HasBijectiveAntipode.antipode_inverse] at t
    exact (LinearMap.congr_fun e x).symm.trans t.symm
  intro e
  apply LinearMap.ext
  intro x
  have eq (y : H) : HasBijectiveAntipode.inverse (finite_antipode_bijective k H) y = y := by
    simpa only [e,LinearMap.id_apply] using
      HasBijectiveAntipode.antipode_inverse (finite_antipode_bijective k H) y
  change shift k H x = antipode k x
  rw [shift_apply,eq,eq,e]
  rfl

theorem two (h : exponent k H ∣ 2) : IsMulCommutative H ∧ IsCocomm k H := by
  have e := (two_iff k H).mp h
  constructor
  · refine ⟨⟨fun x y => ?_⟩⟩
    simpa only [e,LinearMap.id_apply] using antipode_mul_antidistrib (R := k) x y
  · constructor
    have t := comul_antipode_reverse (k := k) (H := H)
    rw [e] at t
    simpa using t.symm

end CatLib.HopfExponent
