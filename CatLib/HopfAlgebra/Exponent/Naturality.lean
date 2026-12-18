/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:20:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Specialization
public import CatLib.HopfAlgebra.Transport

/-! # Naturality of twisted powers and field invariance of the exponent -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] {H A : Type u} [Ring H] [Ring A]
    [HopfAlgebra k H] [HopfAlgebra k A] [FiniteDimensional k H] [FiniteDimensional k A]

variable (f : H →ₐc[k] A)

theorem map_shift (x : H) : shift k A (f x) = f (shift k H x) := by
  apply (finite_antipode_bijective k A).1
  apply (finite_antipode_bijective k A).1
  rw [shift_apply, shift_apply, HasBijectiveAntipode.antipode_inverse,
    HasBijectiveAntipode.antipode_inverse, antipode_bialgHom, antipode_bialgHom,
    HasBijectiveAntipode.antipode_inverse, HasBijectiveAntipode.antipode_inverse]

theorem map_power (n : ℕ) (x : H) :
    (power k A n).ofConv (f x) = f ((power k H n).ofConv x) := by
  induction n generalizing x with
  | zero => rw [power_zero, power_zero, CoalgHomClass.counit_comp_apply f, map_smul, map_one]
  | succ n ih =>
    let r := ℛ k x
    let s : Coalgebra.Repr k (f x) _ :=
      ⟨r.index, fun i => f (r.left i), fun i => f (r.right i), by
        rw [← CoalgHomClass.map_comp_comul_apply f x, ← r.eq]
        simp⟩
    rw [power_succ k A n s, power_succ k H n r, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [s, ih, map_shift, map_mul]

theorem test (H : Type u) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] (n : ℕ) :
    exponent k H ∣ n ↔ ∀ x : H, (power k H n).ofConv x = (power k H 0).ofConv x := by
  rw [dvd_iff, ← WithConv.ofConv_injective.eq_iff, LinearMap.ext_iff, power]

theorem subalgebra (hf : Function.Injective f) : exponent k H ∣ exponent k A := by
  rw [test]
  intro x
  apply hf
  rw [← map_power, ← map_power]
  exact (test k A _).mp dvd_rfl _

theorem quotient (hf : Function.Surjective f) : exponent k A ∣ exponent k H := by
  rw [test]
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [map_power, map_power, (test k H _).mp dvd_rfl x]

theorem congr (e : H ≃ₐc[k] A) : exponent k H = exponent k A :=
  Nat.dvd_antisymm (subalgebra k e.toBialgHom e.injective) (quotient k e.toBialgHom e.surjective)

variable (K : Type u) [Field K] [Algebra k K]
variable (H)
local notation "E" => K ⊗[k] H

theorem shift_extend (x : H) : shift K (E) (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] shift k H x := by
  apply (finite_antipode_bijective K (E)).1
  apply (finite_antipode_bijective K (E)).1
  rw [shift_apply, shift_apply, HasBijectiveAntipode.antipode_inverse,
    HasBijectiveAntipode.antipode_inverse]
  simp [TensorProduct.antipode_def]

theorem power_extend (n : ℕ) (x : H) :
    (power K (E) n).ofConv (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] (power k H n).ofConv x := by
  induction n generalizing x with
  | zero => exact ordinary_extend k H K 0 x
  | succ n ih =>
    let r := ℛ k x
    rw [power_succ K (E) n (extendRepr k H K r), power_succ k H n r, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp [extendRepr, ih, shift_extend, Algebra.TensorProduct.tmul_mul_tmul]

theorem baseChange : exponent K (E) = exponent k H := by
  apply Nat.dvd_antisymm
  · rw [dvd_iff, ← WithConv.ofConv_injective.eq_iff]
    ext x
    change (power K (E) (exponent k H)).ofConv (1 ⊗ₜ[k] x) = (power K (E) 0).ofConv (1 ⊗ₜ[k] x)
    rw [power_extend, power_extend, (test k H _).mp dvd_rfl x]
  · rw [test]
    intro x
    apply Module.Flat.tensorProduct_mk_injective k H K
    rw [TensorProduct.mk_apply, TensorProduct.mk_apply, ← power_extend, ← power_extend]
    exact (test K (E) _).mp dvd_rfl _

end CatLib.HopfExponent
