/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:40:54 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Integral eigenvalues in finite integral algebras

After adjoining algebraic-integer coefficients, an algebra finite over
the integers is still finite over the new coefficient ring. This controls
the spectrum of sums of representation matrices even when the matrices do
not commute.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem integral_of_eigenvalue_of_integral_endomorphism {T : Module.End k V} (ht : IsIntegral ℤ T)
    {r : k} (hr : T.HasEigenvalue r) : IsIntegral ℤ r := by
  obtain ⟨v,hv,nv⟩ := hr.exists_hasEigenvector
  obtain ⟨P,mon,ann⟩ := ht
  refine ⟨P,mon,?_⟩
  let Q := P.map (algebraMap ℤ k)
  have zero : aeval T Q = 0 := by rw [show Q = _ from rfl, aeval_map_algebraMap]; exact ann
  have eq := Module.End.aeval_apply_of_hasEigenvector (p := Q) (show T.HasEigenvector r v from ⟨hv,nv⟩)
  rw [zero,LinearMap.zero_apply] at eq
  change aeval r P = 0
  simpa only [Q,eval_map_algebraMap] using (smul_eq_zero.mp eq.symm).resolve_right nv

theorem integral_trace_of_integral_endomorphism [IsAlgClosed k] [FiniteDimensional k V] {T : Module.End k V}
    (ht : IsIntegral ℤ T) : IsIntegral ℤ (LinearMap.trace k V T) := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits T.charpoly)]
  apply IsIntegral.multiset_sum
  intro r hr
  apply integral_of_eigenvalue_of_integral_endomorphism ht
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly T r).mpr ((mem_roots T.charpoly_monic.ne_zero).mp hr)

end

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Module.Finite ℤ A]

/-- An algebraic-integer combination of elements of a finite integral
algebra acts integrally in every complex representation. -/
theorem integral_weighted_representation {ι : Type*} [Fintype ι]
    (ρ : A →+* Module.End ℂ V) (c : ι → ℂ) (hc : ∀ i, IsIntegral ℤ (c i)) (a : ι → A) :
    IsIntegral ℤ (∑ i, c i • ρ (a i)) := by
  let R := integralClosure ℤ ℂ
  let u : ι → R := fun i => ⟨c i,hc i⟩
  let F : (R ⊗[ℤ] A) →ₐ[ℤ] Module.End ℂ V :=
    Algebra.TensorProduct.lift (((algebraMap ℂ (Module.End ℂ V)).comp R.val.toRingHom).toIntAlgHom)
      ρ.toIntAlgHom (fun x y => Algebra.commutes (x : ℂ) (ρ y))
  let T : R ⊗[ℤ] A := ∑ i, u i ⊗ₜ[ℤ] a i
  have hT : IsIntegral ℤ T := isIntegral_trans T (IsIntegral.of_finite R T)
  have h := hT.map F
  have val (i : ι) : F (u i ⊗ₜ[ℤ] a i) = c i • ρ (a i) := by
    change algebraMap ℂ (Module.End ℂ V) (c i) * ρ (a i) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simpa only [T,map_sum,val] using h

end CatLib
