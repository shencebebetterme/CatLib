/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:31:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicExampleCosets
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Analysis.Real.Sqrt

/-! # Normalized dimensions and nonintegrality of the proposed squared bound -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n : ℕ} [NeZero n]

/-- Equation (10.3), evaluated at the simple generating the right coset. -/
def normalized (E : Set (Label n)) (x : Label n) : ℝ :=
  Real.sqrt ((mass E : ℝ) / mass (coset E x)) * dim x

theorem first_normalized : normalized (localPart (X n)) (X n) = 2 := by
  rw [normalized,local_mass,first_coset_mass,dim_X]
  norm_num

theorem last_normalized (hn : 2 ≤ n) : normalized (localPart (dual (X n))) (X n) = 1 := by
  rw [normalized,dual_local_mass,last_coset_mass hn,dim_X]
  have h : Real.sqrt (6 / 24) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  push_cast
  rw [h]
  norm_num

def localQuotient (x : Label n) : ℝ := (mass (localPart x) : ℝ) / dim x

def adjointQuotient (x : Label n) : ℝ := (mass (adjoint x) : ℝ) / dim x

theorem local_quotient : localQuotient (X n) = 3 := by
  norm_num [localQuotient,local_mass,dim_X]

theorem adjoint_quotient :
    adjointQuotient (X n) = 6^(n-1) * localQuotient (X n) := by
  rw [adjointQuotient,adjoint_mass,dim_X,local_quotient]
  push_cast
  have hn := NeZero.pos n
  calc
    (6 : ℝ)^n / 2 = 6^(n-1+1) / 2 := by rw [Nat.sub_add_cancel hn]
    _ = _ := by rw [pow_succ]; ring

theorem two_factors : adjointQuotient (X 2) = 18 ∧ localQuotient (X 2) = 3 ∧
    mass (Set.univ : Set (Label 2)) = 72 := by
  norm_num [adjoint_quotient,local_quotient,global_mass]

theorem squared_quotient : (mass (localPart (X n)) : ℝ) / dim (X n)^2 = 3/2 := by
  norm_num [local_mass,dim_X]

theorem nonintegral_squared_quotient :
    ¬ IsIntegral ℤ ((mass (localPart (X n)) : ℝ) / dim (X n)^2) := by
  rw [squared_quotient]
  intro h
  have hi : IsIntegral ℤ (3/2 : ℚ) :=
    (isIntegral_algebraMap_iff (B := ℝ)).mp (by simpa using h)
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (k : ℚ) = 3 / 2 at hk
  have hk' : k * 2 = 3 := by exact_mod_cast (eq_div_iff (by norm_num)).mp hk
  omega


end CatLib.Frobenius.CyclicExample
