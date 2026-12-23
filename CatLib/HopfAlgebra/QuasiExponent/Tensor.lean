/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:08:35 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Naturality
public import CatLib.HopfAlgebra.Exponent.Characters
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # Quasi-exponent of a tensor product, by finite differences -/

public section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv HopfExponent TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable (k H A : Type u) [Field k] [Ring H] [Ring A] [HopfAlgebra k H] [HopfAlgebra k A]
  [FiniteDimensional k H] [FiniteDimensional k A]
local notation "B" => H ⊗[k] A

theorem shift_tmul (x : H) (y : A) :
    shift k (B) (x ⊗ₜ[k] y) = shift k H x ⊗ₜ[k] shift k A y := by
  apply (finite_antipode_bijective k (B)).1
  apply (finite_antipode_bijective k (B)).1
  rw [shift_apply, HasBijectiveAntipode.antipode_inverse,
    HasBijectiveAntipode.antipode_inverse]
  simp [shift_apply]

theorem power_tmul (n : ℕ) (x : H) (y : A) :
    (power k (B) n).ofConv (x ⊗ₜ[k] y) =
      (power k H n).ofConv x ⊗ₜ[k] (power k A n).ofConv y := by
  induction n generalizing x y with
  | zero =>
    simp [power_zero, Algebra.TensorProduct.one_def, smul_tmul', mul_smul]
  | succ n ih =>
    let r := ℛ k x
    let s := ℛ k y
    rw [power_succ k (B) n (r.tmul s), power_succ k H n r, power_succ k A n s]
    simp only [Coalgebra.Repr.tmul, Finset.sum_product, ih, shift_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, sum_tmul, tmul_sum]
    rw [Finset.sum_comm]

private def step (M : Type*) [AddCommGroup M] (n : ℕ) : AddMonoid.End (ℕ → M) where
  toFun f j := f (n+j) - f j
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [add_sub_add_comm]

private theorem step_apply {M : Type*} [AddCommGroup M] (n : ℕ) (f : ℕ → M) (j : ℕ) :
    step M n f j = f (n+j) - f j := rfl

private theorem step_pow (n m : ℕ) (x : H) :
    (step H n ^ m) (fun i => (power k H i).ofConv x) =
      (fun i => difference k H n m i x) := by
  induction m with
  | zero => funext j; rw [difference_zero]; rfl
  | succ m ih =>
    rw [pow_succ']
    funext j
    rw [difference_succ, LinearMap.sub_apply]
    exact congrArg (fun f : ℕ → H => f (n+j) - f j) ih

theorem difference_later {n m : ℕ} (e : difference k H n m 0 = 0)
    {a : ℕ} (ha : m ≤ a) (j : ℕ) : difference k H n a j = 0 := by
  rw [difference, pow_eq_zero_of_le ha ((difference_iff k H n m).mp e), zero_mul, map_zero]

/-- Leibniz rule for iterated differences. Each step consumes a difference
on one of the factors, with a possible translation of the other sequence. -/
private theorem steps_vanish {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] {n m r : ℕ} (f : ℕ → ℕ → X) (g : ℕ → ℕ → Y)
    (df : ∀ i z, f (i+1) z = f i (n+z) - f i z)
    (dg : ∀ i z, g (i+1) z = g i (n+z) - g i z)
    (a : ∀ i, m ≤ i → ∀ z, f i z = 0) (b : ∀ j, r ≤ j → ∀ z, g j z = 0)
    (t i j l : ℕ) (s : m+r ≤ t+i+j) :
    (step (X ⊗[k] Y) n ^ t) (fun z => f i z ⊗ₜ[k] g j (l+z)) = 0 := by
  induction t generalizing i j l with
  | zero =>
    rw [pow_zero]
    change (fun z => f i z ⊗ₜ[k] g j (l+z)) = 0
    funext z
    by_cases h : m ≤ i
    · simp [a i h]
    · simp [b j (by omega)]
  | succ t ih =>
    rw [pow_succ]
    change (step (X ⊗[k] Y) n ^ t) (step (X ⊗[k] Y) n (fun z =>
      f i z ⊗ₜ[k] g j (l+z))) = 0
    have eq : step (X ⊗[k] Y) n (fun z => f i z ⊗ₜ[k] g j (l+z)) =
        (fun z => f (i+1) z ⊗ₜ[k] g j (l+n+z)) +
        (fun z => f i z ⊗ₜ[k] g (j+1) (l+z)) := by
      funext z
      simp only [step_apply, df, dg, Pi.add_apply, sub_tmul, tmul_sub, add_assoc, add_left_comm n l]
      rw [sub_add_sub_cancel]
    rw [eq, map_add, ih (i+1) j (l+n) (by omega), ih i (j+1) l (by omega), add_zero]

theorem tensor_difference {n m r : ℕ} (a : difference k H n m 0 = 0)
    (b : difference k A n r 0 = 0) : difference k (B) n (m+r) 0 = 0 := by
  ext x y
  have eq := steps_vanish k (n := n) (m := m) (r := r)
    (fun i j => difference k H n i j x) (fun i j => difference k A n i j y)
    (fun i z => by rw [difference_succ, LinearMap.sub_apply])
    (fun i z => by rw [difference_succ, LinearMap.sub_apply])
    (fun i h z => by rw [difference_later k H a h, LinearMap.zero_apply])
    (fun i h z => by rw [difference_later k A b h, LinearMap.zero_apply])
    (m+r) 0 0 0 (by omega)
  simp only [difference_zero, zero_add, ← power_tmul] at eq
  exact congrFun ((step_pow k (B) n (m+r) (x ⊗ₜ[k] y)).symm.trans eq) 0

theorem tensor_left (n m j : ℕ) (x : H) :
    difference k (B) n m j (x ⊗ₜ[k] 1) = difference k H n m j x ⊗ₜ[k] (1 : A) := by
  induction m generalizing j with
  | zero => rw [difference_zero, difference_zero, power_tmul, power_at_one]
  | succ m ih => rw [difference_succ, difference_succ, LinearMap.sub_apply,
      LinearMap.sub_apply, ih, ih, sub_tmul]

theorem tensor_right (n m j : ℕ) (y : A) :
    difference k (B) n m j (1 ⊗ₜ[k] y) = (1 : H) ⊗ₜ[k] difference k A n m j y := by
  induction m generalizing j with
  | zero => rw [difference_zero, difference_zero, power_tmul, power_at_one]
  | succ m ih => rw [difference_succ, difference_succ, LinearMap.sub_apply,
      LinearMap.sub_apply, ih, ih, tmul_sub]

/-- Etingof–Gelaki Proposition 2.5(4). -/
theorem tensor [CharZero k] :
    qexp k (B) = Nat.lcm (qexp k H) (qexp k A) := by
  have : Nontrivial H := Bialgebra.nontrivial k
  have : Nontrivial A := Bialgebra.nontrivial k
  apply Nat.dvd_antisymm
  · obtain ⟨m,a⟩ := (difference_test k H _).mp (Nat.dvd_lcm_left _ (qexp k A))
    obtain ⟨r,b⟩ := (difference_test k A _).mp (Nat.dvd_lcm_right (qexp k H) _)
    exact (difference_test k (B) _).mpr ⟨m+r, tensor_difference k H A a b⟩
  · obtain ⟨m,e⟩ := (difference_test k (B) _).mp dvd_rfl
    refine Nat.lcm_dvd ((difference_test k H _).mpr ⟨m,LinearMap.ext fun x => ?_⟩)
      ((difference_test k A _).mpr ⟨m,LinearMap.ext fun y => ?_⟩)
    · have z := tensor_left k H A (qexp k (B)) m 0 x
      apply Module.Flat.tensorProduct_mk_injective k H A
      rw [e, LinearMap.zero_apply] at z
      simpa using congrArg (TensorProduct.comm k H A) z.symm
    · have z := tensor_right k H A (qexp k (B)) m 0 y
      apply Module.Flat.tensorProduct_mk_injective k A H
      rw [e, LinearMap.zero_apply] at z
      simpa using z.symm

end CatLib.QuasiExponent
