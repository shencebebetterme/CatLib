/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:45:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPower
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Specializing a representation with an integral weight lattice

It suffices to check that all divided powers and both torus generators
have Laurent-polynomial entries in the chosen basis. The integral form
then preserves the free lattice. Evaluate its matrices at `q` and extend
scalars to obtain the representation of the specialized algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] (D : Datum k ι) (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
  (ρ : U (generic D) →ₐ[Frac] Module.End Frac (Ω → Frac))
  (hpow : ∀ (s : Half) i n (a : Ω), ∃ v : Ω → Coeff, ∀ b,
    ρ (divided D s i n) (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b))
  (hK : ∀ i (a : Ω), ∃ v : Ω → Coeff, ∀ b,
    ρ (K (generic D) i) (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b))
  (hKinv : ∀ i (a : Ω), ∃ v : Ω → Coeff, ∀ b,
    ρ (Kinv (generic D) i) (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b))

namespace IntegralRepresentation

theorem matrix_injective :
    Function.Injective ((algebraMap Coeff Frac).mapMatrix (m := Ω)) := by
  intro x y h
  apply Matrix.ext
  intro i j
  exact IsFractionRing.injective Coeff Frac (congrFun (congrFun h i) j)

theorem map_smul {R : Type*} [CommRing R] (φ : Coeff →+* R) (c : Coeff)
    (A : Matrix Ω Ω Coeff) : φ.mapMatrix (c • A) = φ c • φ.mapMatrix A := by
  ext i j
  exact map_mul φ c (A i j)

include hpow hK hKinv in
theorem exists_matrix (x : integral D) :
    ∃ M : Matrix Ω Ω Coeff,
      (algebraMap Coeff Frac).mapMatrix M = LinearMap.toMatrixAlgEquiv' (ρ x.val) := by
  have gen (y : U (generic D)) (hy : ∀ a : Ω, ∃ v : Ω → Coeff, ∀ b,
      ρ y (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b)) :
      ∃ M : Matrix Ω Ω Coeff, (algebraMap Coeff Frac).mapMatrix M =
        LinearMap.toMatrixAlgEquiv' (ρ y) := by
    choose v hv using hy
    refine ⟨Matrix.of fun b a => v a b, ?_⟩
    ext b a
    simp only [Pi.basisFun_apply] at hv
    exact (hv a b).symm
  obtain ⟨x,hx⟩ := x
  change ∃ M : Matrix Ω Ω Coeff,
    (algebraMap Coeff Frac).mapMatrix M = LinearMap.toMatrixAlgEquiv' (ρ x)
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨s,i,n,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact gen _ (hpow s i n)
    · exact gen _ (hK i)
    · exact gen _ (hKinv i)
  | algebraMap c =>
    refine ⟨c • (1 : Matrix Ω Ω Coeff), ?_⟩
    rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one (A := U (generic D)),
      ← IsScalarTower.algebraMap_smul Frac c (1 : U (generic D)), _root_.map_smul,
      _root_.map_smul, map_one, map_one]
  | add x y _ _ hx hy =>
    obtain ⟨M,hM⟩ := hx
    obtain ⟨N,hN⟩ := hy
    exact ⟨M+N, by rw [map_add, hM, hN, map_add, map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M,hM⟩ := hx
    obtain ⟨N,hN⟩ := hy
    exact ⟨M*N, by rw [map_mul, hM, hN, map_mul, map_mul]⟩

/-- Restriction of the generic action to the free Laurent lattice. -/
def lattice : integral D →+* Matrix Ω Ω Coeff where
  toFun x := (exists_matrix D Ω ρ hpow hK hKinv x).choose
  map_zero' := by
    apply matrix_injective Ω
    rw [(exists_matrix D Ω ρ hpow hK hKinv _).choose_spec, Subalgebra.coe_zero,
      map_zero, map_zero, map_zero]
  map_one' := by
    apply matrix_injective Ω
    rw [(exists_matrix D Ω ρ hpow hK hKinv _).choose_spec, Subalgebra.coe_one,
      map_one, map_one, map_one]
  map_add' x y := by
    apply matrix_injective Ω
    rw [(exists_matrix D Ω ρ hpow hK hKinv _).choose_spec, map_add,
      (exists_matrix D Ω ρ hpow hK hKinv x).choose_spec,
      (exists_matrix D Ω ρ hpow hK hKinv y).choose_spec, Subalgebra.coe_add, map_add, map_add]
  map_mul' x y := by
    apply matrix_injective Ω
    rw [(exists_matrix D Ω ρ hpow hK hKinv _).choose_spec, map_mul,
      (exists_matrix D Ω ρ hpow hK hKinv x).choose_spec,
      (exists_matrix D Ω ρ hpow hK hKinv y).choose_spec, Subalgebra.coe_mul, map_mul, map_mul]

theorem lattice_spec (x : integral D) :
    (algebraMap Coeff Frac).mapMatrix (lattice D Ω ρ hpow hK hKinv x) =
      LinearMap.toMatrixAlgEquiv' (ρ x.val) :=
  (exists_matrix D Ω ρ hpow hK hKinv x).choose_spec

def evaluated : integral D →+* Matrix Ω Ω k :=
  (eval D.q).mapMatrix.comp (lattice D Ω ρ hpow hK hKinv)

theorem evaluated_smul (c : Coeff) (x : integral D) :
    evaluated D Ω ρ hpow hK hKinv (c • x) =
      eval D.q c • evaluated D Ω ρ hpow hK hKinv x := by
  have e : lattice D Ω ρ hpow hK hKinv (c • x) = c • lattice D Ω ρ hpow hK hKinv x := by
    apply matrix_injective Ω
    rw [lattice_spec, map_smul, lattice_spec, Subalgebra.coe_smul,
      ← IsScalarTower.algebraMap_smul Frac, _root_.map_smul, _root_.map_smul]
  rw [evaluated, RingHom.comp_apply, RingHom.comp_apply, e, map_smul]

def specializedMatrix : Specialized D →ₐ[k] Matrix Ω Ω k :=
  letI := (eval D.q).toAlgebra
  letI := Algebra.compHom (Matrix Ω Ω k) (eval D.q)
  liftEquiv D _ (AlgHom.mk' (evaluated D Ω ρ hpow hK hKinv)
    (evaluated_smul D Ω ρ hpow hK hKinv))

theorem specializedMatrix_apply (x : integral D) :
    specializedMatrix D Ω ρ hpow hK hKinv (specialize D x) =
      evaluated D Ω ρ hpow hK hKinv x := by
  let := (eval D.q).toAlgebra
  let := Algebra.compHom (Matrix Ω Ω k) (eval D.q)
  let : IsScalarTower Coeff k (Matrix Ω Ω k) := IsScalarTower.of_algebraMap_eq' rfl
  let f : integral D →ₐ[Coeff] Matrix Ω Ω k := AlgHom.mk' (evaluated D Ω ρ hpow hK hKinv)
    (evaluated_smul D Ω ρ hpow hK hKinv)
  exact (AlgHom.liftEquiv_tmul f (1 : k) x).trans (one_smul _ _)

end IntegralRepresentation
open IntegralRepresentation

/-- Specialize a finite representation after checking its integral generators. -/
def specializeRep : Specialized D →ₐ[k] Module.End k (Ω → k) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp (specializedMatrix D Ω ρ hpow hK hKinv)

/-- Each matrix column of an integral element specializes by evaluation
of its Laurent entries, independently of the chosen witnesses. -/
theorem specializeRep_apply (x : integral D) (a : Ω) (v : Ω → Coeff)
    (h : ∀ b, ρ x.val (Pi.basisFun Frac Ω a) b = algebraMap Coeff Frac (v b)) (b : Ω) :
    specializeRep D Ω ρ hpow hK hKinv (specialize D x) (Pi.basisFun k Ω a) b =
      eval D.q (v b) := by
  simp only [Pi.basisFun_apply] at h ⊢
  have e : lattice D Ω ρ hpow hK hKinv x b a = v b :=
    IsFractionRing.injective Coeff Frac
      ((congrFun (congrFun (lattice_spec D Ω ρ hpow hK hKinv x) b) a).trans (h b))
  change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv'
    (specializedMatrix D Ω ρ hpow hK hKinv (specialize D x))) b a = _
  rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', specializedMatrix_apply]
  exact congrArg (eval D.q) e

end CatLib.QuantumGroup.Lusztig
