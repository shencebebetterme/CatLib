/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:49:03 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Antipode
public import CatLib.HopfAlgebra.Exponent.Triangular

/-! # Quasi-exponents under subalgebras, quotients and field extensions -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] {H A : Type u} [Ring H] [Ring A]
    [HopfAlgebra k H] [HopfAlgebra k A] [FiniteDimensional k H] [FiniteDimensional k A]
    (f : H →ₐc[k] A)

theorem map_difference (n m j : ℕ) (x : H) :
    difference k A n m j (f x) = f (difference k H n m j x) := by
  induction m generalizing j with
  | zero => rw [difference_zero,difference_zero,HopfExponent.map_power]
  | succ m ih =>
    rw [difference_succ,difference_succ,LinearMap.sub_apply,LinearMap.sub_apply,ih,ih,map_sub]

variable [CharZero k]

theorem subalgebra (hf : Function.Injective f) : qexp k H ∣ qexp k A := by
  obtain ⟨m,hm⟩ := (difference_test k A _).mp (dvd_rfl (a := qexp k A))
  refine (difference_test k H _).mpr ⟨m,LinearMap.ext fun x => hf ?_⟩
  rw [← map_difference,hm,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem quotient (hf : Function.Surjective f) : qexp k A ∣ qexp k H := by
  obtain ⟨m,hm⟩ := (difference_test k H _).mp (dvd_rfl (a := qexp k H))
  refine (difference_test k A _).mpr ⟨m,LinearMap.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := hf x
  rw [map_difference,hm,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

variable (H) (K : Type u) [Field K] [Algebra k K] [CharZero K]

theorem baseChange : qexp K (K ⊗[k] H) = qexp k H := by
  apply Nat.dvd_antisymm
  · obtain ⟨m,hm⟩ := (difference_test k H _).mp (dvd_rfl (a := qexp k H))
    refine (difference_test K _ _).mpr ⟨m,?_⟩
    ext x
    change difference K (K ⊗[k] H) (qexp k H) m 0 (1 ⊗ₜ[k] x) = 0
    rw [difference_extend,hm]
    simp
  · obtain ⟨m,hm⟩ := (difference_test K _ _).mp (dvd_rfl (a := qexp K (K ⊗[k] H)))
    refine (difference_test k H _).mpr ⟨m,LinearMap.ext fun x => ?_⟩
    apply Module.Flat.tensorProduct_mk_injective k H K
    rw [TensorProduct.mk_apply,TensorProduct.mk_apply,← difference_extend,hm]
    simp

theorem trivial_of_one (h : qexp k H = 1) (x : H) :
    x = counit (R := k) x • (1 : H) := by
  have inv := orderOf_dvd_iff_pow_eq_one.mp (square_order k H)
  rw [h,pow_one] at inv
  have := (IntegralPairing.semisimple_pair_of_involutive k H inv).1
  rw [semisimple] at h
  have e := power_exponent k H
  rw [h,power_one] at e
  change (toConv LinearMap.id : WithConv (H →ₗ[k] H)).ofConv x = _
  rw [e,LinearMap.convOne_apply,Algebra.algebraMap_eq_smul_one]

open scoped MonoidAlgebra
variable (G : Type u) [Group G] [Finite G]

theorem group_algebra : qexp k k[G] = Monoid.exponent G := by
  rw [eq_exponent,HopfExponent.group_algebra]
  rw [HopfExponent.group_algebra]
  exact ne_zero_of_dvd_ne_zero Nat.card_pos.ne' Group.exponent_dvd_nat_card

end CatLib.QuasiExponent
