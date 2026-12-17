/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:01:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerSpecialization
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Generators and structure maps of the divided-power specialization -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "S" => Specialized D

/-- Every specialized element is a sum of scalar multiples of integral elements. -/
@[elab_as_elim]
theorem specialized_induction {P : S → Prop} (x : S)
    (of_integral : ∀ y : integral D, P (specialize D y))
    (smul : ∀ r : k, ∀ y, P y → P (r • y))
    (add : ∀ y z, P y → P z → P (y + z)) : P x := by
  let := (eval D.q).toAlgebra
  change k ⊗[Coeff] (integral D) at x
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    have h := smul a _ (of_integral y)
    change P (a • ((1 : k) ⊗ₜ[Coeff] y)) at h
    rw [smul_tmul', smul_eq_mul, mul_one] at h
    exact h
  | add y z hy hz => exact add _ _ hy hz

/-- Algebra maps out of the specialization are determined by all divided
powers and both toral generators. -/
theorem specialized_hom_ext {A : Type*} [Semiring A] [Algebra k A]
    {f g : S →ₐ[k] A} (hp : ∀ s i n, f (dp D s i n) = g (dp D s i n))
    (ht : ∀ i, f (specialize D (torus D i)) = g (specialize D (torus D i)))
    (hi : ∀ i, f (specialize D (torusInv D i)) = g (specialize D (torusInv D i))) : f = g := by
  apply AlgHom.ext
  intro x
  induction x using specialized_induction D with
  | smul r x hx => rw [map_smul, hx, map_smul]
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | of_integral x =>
    obtain ⟨x,hx⟩ := x
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s,i,n,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact hp _ _ _
      · exact ht _
      · exact hi _
    | algebraMap c =>
      change f (specialize D (algebraMap Coeff (integral D) c)) = g (specialize D _)
      rw [Algebra.algebraMap_eq_smul_one, specialize_smul, map_one, map_smul, map_one]
      change _ = g (specialize D (algebraMap Coeff (integral D) c))
      rw [Algebra.algebraMap_eq_smul_one, specialize_smul, map_one, map_smul, map_one]
    | add x y hx hy ex ey =>
      let a : integral D := ⟨x,hx⟩
      let b : integral D := ⟨y,hy⟩
      change f (specialize D (a+b)) = g (specialize D (a+b))
      rw [map_add, map_add, map_add, ex, ey]
    | mul x y hx hy ex ey =>
      let a : integral D := ⟨x,hx⟩
      let b : integral D := ⟨y,hy⟩
      change f (specialize D (a*b)) = g (specialize D (a*b))
      rw [map_mul, map_mul, map_mul, ex, ey]

theorem specializedAugmentation_apply (x : integral D) :
    specializedAugmentation D (specialize D x) = eval D.q (integralAugmentation D x) := by
  let := (eval D.q).toAlgebra
  let f := (Algebra.ofId Coeff k).comp (integralAugmentation D)
  exact (AlgHom.liftEquiv_tmul f (1 : k) x).trans (one_smul _ _)

theorem integralAugmentation_val (x : integral D) :
    algebraMap Coeff Frac (integralAugmentation D x) = augmentation (generic D) x.val :=
  (augmentation_integral D x).choose_spec

@[simp] theorem counit_torus (i : ι) :
    specializedAugmentation D (specialize D (torus D i)) = 1 := by
  rw [specializedAugmentation_apply]
  suffices integralAugmentation D (torus D i) = 1 by rw [this, map_one]
  apply IsFractionRing.injective Coeff Frac
  rw [integralAugmentation_val, map_one]
  exact augmentation_gen (generic D) (.K i)

@[simp] theorem counit_torusInv (i : ι) :
    specializedAugmentation D (specialize D (torusInv D i)) = 1 := by
  rw [specializedAugmentation_apply]
  suffices integralAugmentation D (torusInv D i) = 1 by rw [this, map_one]
  apply IsFractionRing.injective Coeff Frac
  rw [integralAugmentation_val, map_one]
  exact augmentation_gen (generic D) (.Kinv i)

theorem counit_dp (s : Half) (i : ι) (n : ℕ) :
    specializedAugmentation D (dp D s i n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [dp, specializedAugmentation_apply, ite_eq_right (Nat.succ_ne_zero n)]
    suffices integralAugmentation D (power D s i (n+1)) = 0 by rw [this, map_zero]
    apply IsFractionRing.injective Coeff Frac
    rw [integralAugmentation_val]
    cases s <;> simp [power, divided, root, E, F, epsilon]

variable [CharZero k]

theorem coproduct_pos (i : ι) (n : ℕ) :
    specializedCoproduct D (dp D .pos i n) =
      ∑ p ∈ antidiagonal n, weight (D.param i) (-(p.1 : ℤ)*p.2) •
        (dp D .pos i p.1 ⊗ₜ[k] (specialize D (torus D i) ^ p.1 * dp D .pos i p.2)) := by
  rw [specializedCoproduct_dp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun r hr => ?_
  simp only [tensorTerm, specializeTensor_tmul, map_mul, map_pow, dp,
    Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hr))]

theorem coproduct_neg (i : ι) (n : ℕ) :
    specializedCoproduct D (dp D .neg i n) =
      ∑ p ∈ antidiagonal n, weight (D.param i) (-(p.1 : ℤ)*p.2) •
        ((specialize D (torusInv D i) ^ p.2 * dp D .neg i p.1) ⊗ₜ[k] dp D .neg i p.2) := by
  rw [specializedCoproduct_dp, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun r hr => ?_
  simp only [tensorTerm, specializeTensor_tmul, map_mul, map_pow, dp, Prod.swap,
    Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hr)), neg_mul, mul_comm (r : ℤ)]

end CatLib.QuantumGroup.Lusztig
