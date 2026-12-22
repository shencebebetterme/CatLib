/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:40:54 +08:00
-/
module

public import CatLib.LinearAlgebra.Scott
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Centralizers of diagonalizable operators -/

@[expose] public section
noncomputable section
namespace CatLib.Scott
open Module LinearMap
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [fd : FiniteDimensional ℂ V]

theorem periodic_basis {r : ℕ} (d : finrank ℂ V = r)
    (T : End ℂ V) {n : ℕ} (hn : n ≠ 0) (period : T^n = 1) :
    ∃ (b : Basis (Fin r) ℂ V) (z : Fin r → ℂ),
      (∀ i, T (b i) = z i • b i) ∧ (∀ i, z i ^ n = 1) := by
  subst r
  have simple : T.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) (show (n:ℂ) ≠ 0 by exact_mod_cast hn)
        one_ne_zero).squarefree
    simp [period]
  let S := ⋃ z : ℂ, (T.eigenspace z : Set V)
  have span : Submodule.span ℂ S = ⊤ := by
    simpa [S,Submodule.span_iUnion] using simple.iSup_eigenspace_eq_top
  obtain ⟨v,hv,total,independent⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let b := Basis.mk independent (le_of_eq (total.trans span).symm)
  have eig (i) : ∃ z, T.HasEigenvector z (b i) := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hv i)
    exact ⟨z,by simpa [b] using hz,b.ne_zero i⟩
  choose z hz using eig
  rw [← (show finrank ℂ (Submodule.span ℂ S) = finrank ℂ V by rw [span,finrank_top])]
  refine ⟨b,z,fun i => (hz i).apply_eq_smul,fun i => ?_⟩
  apply smul_left_injective ℂ (b.ne_zero i)
  simpa only [period,Module.End.one_apply,one_smul] using ((hz i).pow_apply n).symm

omit [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι] (b : Basis ι ℂ V) (T : End ℂ V) (z : ι → ℂ)
    (eig : ∀ i, T (b i) = z i • b i)

include eig in
theorem mat : LinearMap.toMatrix b b T = Matrix.diagonal z := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [LinearMap.toMatrix_apply,eig]
  · simp [LinearMap.toMatrix_apply,eig,h]

include eig in
theorem det : LinearMap.det T = ∏ i, z i := by
  rw [← LinearMap.det_toMatrix b,mat b T z eig,Matrix.det_diagonal]

theorem mem_fixed (A : V ≃ₗ[ℂ] V) (x : End ℂ V) :
    x ∈ ker (diff A) ↔ A.toLinearMap * x = x * A.toLinearMap := by
  rw [fixed]
  constructor
  · intro h
    ext v
    simpa using LinearMap.congr_fun h (A v)
  · intro h
    ext v
    simpa using LinearMap.congr_fun h (A.symm v)

include fd in
theorem count (A : V ≃ₗ[ℂ] V) (h : ∀ i, A (b i) = z i • b i) :
    Fintype.card {p : ι × ι // z p.1 = z p.2} ≤ finrank ℂ (ker (diff A)) := by
  let J := {p : ι × ι // z p.1 = z p.2}
  let E : (J → ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun f => Matrix.of fun i j => if t : z i = z j then f ⟨(i,j),t⟩ else 0
      map_add' := by intros;ext;simp;split <;> simp
      map_smul' := by intros;ext;simp }
  have inj : Function.Injective E := by
    intro f g e
    funext p
    obtain ⟨⟨i,j⟩,t⟩ := p
    simpa [E,t] using congrArg (fun M : Matrix ι ι ℂ => M i j) e
  let L := (LinearMap.toMatrix b b).symm.toLinearMap.comp E
  have le : range L ≤ ker (diff A) := by
    rintro _ ⟨f,rfl⟩
    rw [mem_fixed]
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_mul,LinearMap.toMatrix_mul,mat b A.toLinearMap z h]
    have m : LinearMap.toMatrix b b (L f) = E f := (LinearMap.toMatrix b b).apply_symm_apply _
    rw [m]
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases t : z i = z j <;> simp [E,t,mul_comm]
  have li : Function.Injective L := (LinearMap.toMatrix b b).symm.injective.comp inj
  have d := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj li,Module.finrank_pi] at d
  exact d

end CatLib.Scott
