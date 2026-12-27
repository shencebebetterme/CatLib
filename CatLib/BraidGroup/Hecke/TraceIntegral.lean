/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Rank
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
/-! # Integral traces of representations of a Hecke algebra

Finiteness over a base ring implies integrality of traces after passage
to the fraction field. The conclusion applies to arbitrary products, not
only words chosen from a basis. -/

/-- The trace of a matrix over a field that is integral over a subring is integral. -/
theorem Matrix.isIntegral_trace {R K : Type*} [CommRing R] [Field K] [Algebra R K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (h : IsIntegral R M) :
    IsIntegral R M.trace := by
  refine (isIntegral_algebraMap_iff (B := AlgebraicClosure K)).1 ?_
  have hM : IsIntegral R (M.map (algebraMap K (AlgebraicClosure K))) :=
    h.map ((IsScalarTower.toAlgHom R K (AlgebraicClosure K)).mapMatrix (m := ι))
  rw [show algebraMap K (AlgebraicClosure K) M.trace =
      (M.map (algebraMap K (AlgebraicClosure K))).trace from map_sum _ _ _,
    Matrix.trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun r hr => ?_
  obtain ⟨p, hp, hp0⟩ := hM
  refine ⟨p, hp, ?_⟩
  have hr' := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hr)
  have h1 := spectrum.subset_polynomial_aeval _
    (p.map (algebraMap R (AlgebraicClosure K))) ⟨r, hr', rfl⟩
  simp only [Polynomial.aeval_map_algebraMap, Polynomial.eval_map] at h1
  rw [Polynomial.aeval_def] at h1
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp at hr'
  · rw [hp0, spectrum.zero_eq] at h1
    exact h1

namespace CatLib.HeckeAlgebra
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Trace descent for an action with parameters in the base ring. -/
theorem isIntegral_trace_of_rep (a b : R)
    (σ : HeckeAlgebra K (algebraMap R K a) (algebraMap R K b) n →ₐ[K] Module.End K V)
    (w : List (Fin (n-1))) :
    IsIntegral R (LinearMap.trace K V (σ (w.map (T _ _)).prod)) := by
  classical
  let : Module R V := Module.compHom V (algebraMap R K)
  let : IsScalarTower R K V := IsScalarTower.of_compHom R K V
  let f := fun i : Fin (n-1) => σ (T _ _ i)
  have hq (i) : f i * f i = a • f i + algebraMap R _ b := by
    unfold f
    rw [← map_mul, T_mul_self, map_add, map_smul, AlgHom.commutes,
      IsScalarTower.algebraMap_smul, ← IsScalarTower.algebraMap_apply]
  have hb : ∀ i j : Fin (n-1), j.val = i.val.succ → f i * f j * f i = f j * f i * f j := by
    intro i j h
    simp only [f, ← map_mul, T_braid _ _ i j h]
  have hc : ∀ i j : Fin (n-1), i.val + 2 ≤ j.val → f i * f j = f j * f i := by
    intro i j h
    simp only [f, ← map_mul, T_comm _ _ i j h]
  let ψ := lift a b f hq hb hc
  have hψ : ψ (w.map (T a b)).prod = σ (w.map (T _ _)).prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => lift_T a b f hq hb hc i)
  have := finite R a b n
  have h := (IsIntegral.of_finite R (w.map (T a b)).prod).map ψ
  rw [hψ] at h
  let e := Module.finBasis K V
  rw [LinearMap.trace_eq_matrix_trace K e]
  exact Matrix.isIntegral_trace (h.map ((LinearMap.toMatrixAlgEquiv e).toAlgHom.restrictScalars R))

end CatLib.HeckeAlgebra
