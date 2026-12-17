/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:28:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Reduction
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! # The matrix-algebra lift of a split semisimple algebra

Use the Artin–Wedderburn decomposition on the special fiber. Matrix
units over the two coefficient rings give matching bases and the
entrywise reduction preserves products.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u v
variable {R : Type u} {k : Type*} [CommRing R] [Field k] (π : R →+* k)
    {n : ℕ} (d : Fin n → ℕ)

/-- A finite product of square matrix rings. -/
abbrev Blocks (d : Fin n → ℕ) (R : Type*) :=
  ∀ i, Matrix (Fin (d i)) (Fin (d i)) R

private def entrywise : Blocks d R →ₛₗ[π] Blocks d k where
  toFun x i := π.mapMatrix (x i)
  map_add' x y := funext fun i => map_add π.mapMatrix _ _
  map_smul' a x := by
    ext i j l
    exact map_mul π a (x i j l)

private def unitsBasis (R : Type*) [CommRing R] :
    Basis (Σ i, Fin (d i) × Fin (d i)) R (Blocks d R) :=
  Pi.basis fun i => Matrix.stdBasis R (Fin (d i)) (Fin (d i))

private theorem entrywise_basis (i) :
    entrywise π d (unitsBasis d R i) = unitsBasis d k i := by
  obtain ⟨i,a,b⟩ := i
  simp only [unitsBasis, Pi.basis_apply, Matrix.stdBasis_eq_single]
  funext j
  by_cases h : j = i
  · subst j
    ext x y
    simp [entrywise, RingHom.mapMatrix_apply, Matrix.single_apply, apply_ite π]
  · simp [entrywise, Pi.single_eq_of_ne h]

/-- A split matrix decomposition lifts with its multiplication unchanged. -/
theorem matrixReduction {H : Type v} [Ring H] [Algebra k H] (e : H ≃ₐ[k] Blocks d k) :
    ∃ r : Reduction.{0} π (ULift.{v} (Blocks d R)) H, r.f 1 = 1 ∧
      ∀ x y, r.f (x*y) = r.f x * r.f y := by
  let a : ULift.{v} (Blocks d R) ≃ₐ[R] Blocks d R := ULift.algEquiv
  let r : Reduction.{0} π (ULift.{v} (Blocks d R)) H := {
    f := e.symm.toLinearMap.comp ((entrywise π d).comp a.toLinearMap)
    ι := Σ i, Fin (d i) × Fin (d i)
    b := (unitsBasis d R).map a.symm.toLinearEquiv
    c := (unitsBasis d k).map e.symm.toLinearEquiv
    red := by
      intro i
      simp only [Basis.map_apply, LinearMap.comp_apply, AlgEquiv.toLinearEquiv_apply,
        AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, entrywise_basis] }
  have mul (x y : Blocks d R) : entrywise π d (x*y) = entrywise π d x * entrywise π d y :=
    funext fun i => map_mul π.mapMatrix (x i) (y i)
  have one : entrywise π d 1 = 1 := funext fun i => map_one π.mapMatrix
  refine ⟨r, ?_, fun x y => ?_⟩
  · change e.symm (entrywise π d (a 1)) = _
    rw [map_one, one, map_one]
  · change e.symm (entrywise π d (a (x*y))) = e.symm _ * e.symm _
    rw [map_mul, mul, map_mul]
    rfl

/-- Every semisimple finite-dimensional algebra over an algebraically
closed field admits a finite free algebra lift along the coefficient map. -/
theorem algebraLift (H : Type v) [IsAlgClosed k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] :
    ∃ (A : Type (max u v)) (_ : Ring A) (_ : Algebra R A) (r : Reduction.{0} π A H),
      r.f 1 = 1 ∧ ∀ x y, r.f (x*y) = r.f x * r.f y := by
  obtain ⟨n,d,_,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  exact ⟨ULift.{v} (Blocks d R), inferInstance, inferInstance, matrixReduction π d e⟩

end CatLib.HopfLifting
