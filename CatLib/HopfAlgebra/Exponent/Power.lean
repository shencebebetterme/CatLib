/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:57:03 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Canonical
public import CatLib.HopfAlgebra.Indicators.Power

/-! # Twisted Sweedler powers in convolution and tensor coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)

/-- The inverse square of the antipode. -/
def shift : H →ₐ[k] H :=
  AlgHom.ofLinearMap ((S⁻).toLinearMap ∘ₗ (S⁻).toLinearMap)
    (by simp) (fun a b => by simp [HasBijectiveAntipode.inverse_mul])

theorem shift_apply (x : H) : shift k H x = (S⁻) ((S⁻) x) := rfl

/-- Etingof–Gelaki Definition 2.1. At degree zero the power is the
convolution unit. Each step shifts all the earlier antipode exponents by −2. -/
def power : ℕ → WithConv (H →ₗ[k] H)
  | 0 => 1
  | n+1 => toConv LinearMap.id * toConv ((shift k H).toLinearMap ∘ₗ (power n).ofConv)

theorem power_zero (x : H) : (power k H 0).ofConv x = counit (R := k) x • (1 : H) := by
  rw [power, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]

theorem power_succ (n : ℕ) {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    (power k H (n+1)).ofConv x =
      ∑ i ∈ r.index, r.left i * shift k H ((power k H n).ofConv (r.right i)) := by
  rw [power, r.convMul_apply]
  rfl

theorem power_one : power k H 1 = toConv LinearMap.id := by
  rw [power, power]
  have h : toConv ((shift k H).toLinearMap ∘ₗ
      (1 : WithConv (H →ₗ[k] H)).ofConv) = 1 := by
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    simp [LinearMap.convOne_apply]
  rw [h, mul_one]

theorem power_involutive (h : Function.Involutive (antipode k (A := H))) (n : ℕ) :
    (power k H n).ofConv = HopfIndicator.power k H n := by
  have e : (shift k H).toLinearMap = LinearMap.id := by
    ext x
    change (S⁻) ((S⁻) x) = x
    exact ((h ((S⁻) ((S⁻) x))).symm.trans (by simp))
  unfold HopfIndicator.power
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, e, LinearMap.id_comp, toConv_ofConv, pow_succ']

/-- The canonical tensor with antipode shifts on the H legs. -/
def tensorPower (n : ℕ) : H ⊗[k] D := (convEquiv k H).symm (power k H n)

theorem eval_tensorPower (n : ℕ) (x : H) :
    eval k H x (tensorPower k H n) = (power k H n).ofConv x := by
  rw [← convEquiv_apply, tensorPower, AlgEquiv.apply_symm_apply]

theorem tensorPower_zero : tensorPower k H 0 = 1 := map_one (convEquiv k H).symm

theorem tensorPower_succ (n : ℕ) :
    tensorPower k H (n+1) = (canonical k H).val *
      TensorProduct.map (shift k H).toLinearMap LinearMap.id (tensorPower k H n) := by
  apply (convEquiv k H).injective
  rw [tensorPower, AlgEquiv.apply_symm_apply, map_mul, power]
  congr 1
  · exact WithConv.ext (LinearMap.ext fun x => by rw [convEquiv_apply, eval_canonical]; rfl)
  · apply WithConv.ext
    apply LinearMap.ext
    intro x
    rw [convEquiv_apply, eval_map_left, eval_tensorPower]
    rfl

theorem tensorPower_iff (n : ℕ) : tensorPower k H n = 1 ↔ power k H n = 1 := by
  rw [tensorPower, map_eq_one_iff _ (convEquiv k H).symm.injective]

end CatLib.HopfExponent
