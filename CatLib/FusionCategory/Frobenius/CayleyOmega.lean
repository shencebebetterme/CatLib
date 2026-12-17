/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:16:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FischerPairing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite

/-! # Adjoint determinant operator and its covariance

Over a characteristic-zero field the Cayley operator sends the next power
of the determinant to a scalar multiple of the preceding power. This file
reduces the scalar to a calculation at the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Cayley
open Finset MvPolynomial Equiv Fischer
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable {ι J : Type*} [Fintype ι] {K : Type*} [Field K]

/-- Differentiate once in each listed direction. -/
def partials (s : Finset J) (u : J → ι) (f : MvPolynomial ι K) : MvPolynomial ι K :=
  s.toList.foldr (fun i => pderiv (u i)) f

theorem inner_partials (s : Finset J) (u : J → ι) (f q : MvPolynomial ι K) :
    inner q (partials s u f) = inner (q * ∏ i ∈ s, X (u i)) f := by
  rw [partials, ← Finset.prod_map_toList]
  induction s.toList generalizing q with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, ← inner_mul_X, ih, List.map_cons, List.prod_cons, mul_assoc]

end

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
abbrev Poly (J K : Type*) [Field K] := MvPolynomial (J × J) K

def generic (J K : Type*) [Field K] : Matrix J J (Poly J K) :=
  Matrix.of fun i j => X (i, j)

def D (J K : Type*) [Fintype J] [DecidableEq J] [Field K] := (generic J K).det

def value (g : Matrix J J K) : Poly J K →+* K := eval (fun x => g x.1 x.2)

theorem value_D (g : Matrix J J K) : value g (D J K) = g.det := by
  rw [D, RingHom.map_det]
  congr 1
  ext i j
  exact eval_X (f := fun x : J × J => g x.1 x.2) (i, j)

def right (g : Matrix J J K) : Poly J K →ₐ[K] Poly J K :=
  aeval (fun x : J × J => (generic J K * (C : K →+* Poly J K).mapMatrix g) x.1 x.2)

theorem right_X (g : Matrix J J K) (i j : J) :
    right g (X (i, j)) = ∑ k, g k j • (X (i, k) : Poly J K) := by
  rw [right, aeval_X, Matrix.mul_apply]
  simp [generic, smul_eq_C_mul, mul_comm]

theorem right_D (g : Matrix J J K) :
    right g (D J K) = g.det • D J K := by
  rw [D, AlgHom.map_det, show (right g).mapMatrix (generic J K) =
      generic J K * C.mapMatrix g by
      ext i j : 1
      change right g (X (i,j)) = _
      rw [right, aeval_X],
    Matrix.det_mul, ← RingHom.map_det, smul_eq_C_mul, mul_comm]

theorem right_adjoint (g : Matrix J J K) (f q : Poly J K) :
    inner (right gᵀ q) f = inner q (right g f) := by
  let A (i j : J × J) : K := if i.1 = j.1 then g j.2 i.2 else 0
  apply adjoint _ A
  · rintro ⟨i, j⟩
    simp [Fintype.sum_prod_type, right_X, A, ite_smul, sum_ite_irrel]
  · rintro ⟨i, j⟩
    simp [Fintype.sum_prod_type, right_X, A, ite_smul, sum_ite_irrel]

theorem value_right (g h : Matrix J J K) (f : Poly J K) :
    value h (right g f) = value (h * g) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algHom_C, value]
  | add f q hf hq => simp [hf, hq]
  | mul_X f x ih =>
    obtain ⟨i, j⟩ := x
    rw [map_mul, map_mul, ih, map_mul, right_X, map_sum]
    simp [value, smul_eval, Matrix.mul_apply, mul_comm]

def omega (f : Poly J K) : Poly J K :=
  ∑ σ : Perm J, ((σ.sign : ℤ) : K) • partials univ (fun i => (σ i, i)) f

theorem inner_omega (f q : Poly J K) :
    inner q (omega f) = inner (q * D J K) f := by
  rw [omega, D, Matrix.det_apply', mul_sum, map_sum, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_smul, inner_partials, smul_eq_mul]
  rw [← map_intCast (C : K →+* Poly J K), ← smul_eq_C_mul, mul_smul_comm,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

variable [CharZero K]

theorem omega_relative (g : Matrix J J K) (hg : g.det ≠ 0) (n : ℕ) :
    right g (omega (D J K ^ (n+1))) = g.det ^ n • omega (D J K ^ (n+1)) := by
  apply inner_ext
  intro q
  have h := right_adjoint g (D J K ^ (n+1)) (q * D J K)
  rw [map_mul, right_D, Matrix.det_transpose, mul_smul_comm, map_smul,
      LinearMap.smul_apply, map_pow (right g), right_D, smul_pow, map_smul, pow_succ g.det,
      mul_comm (g.det ^ n), mul_smul, smul_eq_mul, smul_eq_mul] at h
  rw [← right_adjoint, inner_omega, map_smul, inner_omega]
  exact mul_left_cancel₀ hg h

theorem omega_pow (n : ℕ) :
    omega (D J K ^ (n+1)) =
      value 1 (omega (D J K ^ (n+1))) • (D J K ^ n) := by
  have hd : D J K ≠ 0 := by
    intro he
    have h := value_D (1 : Matrix J J K)
    simp [he] at h
  apply mul_left_cancel₀ hd
  apply MvPolynomial.funext
  intro x
  let g := Matrix.of fun i j => x (i, j)
  change value g _ = value g _
  rw [map_mul, map_mul, value_D]
  by_cases hg : g.det = 0
  · simp [hg]
  have h := congrArg (value 1) (omega_relative g hg n)
  rw [value_right, one_mul, smul_eq_C_mul, map_mul, show ∀ k, value (1 : Matrix J J K) (C k) = k
    from fun k => eval_C k] at h
  rw [h, smul_eq_C_mul, map_mul, show ∀ k, value g (C k) = k from fun k => eval_C k,
    map_pow, value_D, mul_comm (g.det ^ n)]

end CatLib.Frobenius.Cayley
