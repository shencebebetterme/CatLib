/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:32:28 +08:00
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The signed matrix and two systems of weights for rank-five descent

The rows are numbered by the underlying simple objects, with the unit
numbered zero. In the self-dual case the signed S matrix squares to a
positive scalar. Its normalized rows have algebraic integer entries.
The weights `q` and `x` come from the signed dimensions and the ordinary
Perron dimensions, respectively.
-/

@[expose] public section
namespace CatLib.RankFive

/-- Data shared by the quadratic and quartic self-dual cases. -/
structure DescentMatrix where
  K : IntermediateField ℚ ℂ
  S : Matrix (Fin 5) (Fin 5) ℂ
  E : ℝ
  π : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 5)
  q : Fin 5 → ℝ
  x : Fin 5 → ℝ
  pos : 0 < E
  unit : S 0 0 = 1
  ne : ∀ i, S i 0 ≠ 0
  real : ∀ i j, ((S i j).re : ℂ) = S i j
  mem : ∀ i j, S i j ∈ K
  symm : S.transpose = S
  square : S * S = (E : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)
  integral : ∀ i j, IsIntegral ℤ (S i j / S i 0)
  action : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) i j, σ (S i j / S i 0) = S (π σ i) j / S (π σ i) 0
  weight : ∀ i, (q i : ℂ) = S i 0 ^ 2 / (E : ℂ)
  qpos : ∀ i, 0 < q i
  xpos : ∀ i, 0 < x i
  qsum : ∑ i, q i = 1
  xsum : ∑ i, x i = 1
  qaction : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) i, σ (q i : ℂ) = (q (π σ i) : ℂ)
  xaction : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) i, σ (x i : ℂ) = (x (π σ i) : ℂ)
  ratio : ∀ i, IsIntegral ℤ ((x i : ℂ) / q i)
  qmin : ∀ σ, q 0 ≤ q (π σ 0)
  xmin : ∀ i, i ≠ 0 → x 0 < x i
  amin : ∀ σ, x 0 / q 0 ≤ x (π σ 0) / q (π σ 0)
  field_eq : K = IntermediateField.adjoin ℚ {(x 0 : ℂ)}

end CatLib.RankFive
