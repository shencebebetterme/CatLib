/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:59:35 +08:00
-/
module

public import CatLib.LieTheory.Semisimple
public import Mathlib.Algebra.Lie.AdjointAction.JordanChevalley
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.Complex.Basic

/-! # Interpolation on differences of eigenvalues -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra Module Polynomial
open scoped Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing

/-- On an eigenbasis of the semisimple part H, suppose S multiplies by the
complex conjugate of each H-eigenvalue. Then ad(S) is a polynomial without
constant term in ad(N+H), for any commuting nilpotent part N (Kirillov 5.61). -/
theorem adjoint_conjugate_interpolation {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Basis ι ℂ V)
    (N H S : End ℂ V) (hN : IsNilpotent N) (hH : H.IsSemisimple) (comm : Commute N H)
    (d : ι → ℂ) (hD : LinearMap.toMatrix b b H = Matrix.diagonal d)
    (hS : LinearMap.toMatrix b b S = Matrix.diagonal (fun i => star (d i))) :
    ∃ p : ℂ[X], p.coeff 0 = 0 ∧ aeval (ad ℂ _ (N + H)) p = ad ℂ _ S := by
  classical
  let e := (LinearMap.toMatrixAlgEquiv b).toLieEquiv
  let mb := (Matrix.stdBasis ℂ ι ι).map e.symm.toLinearEquiv
  let D : Finset ℂ := Finset.univ.image (fun ij : ι × ι => d ij.1 - d ij.2)
  let q := Lagrange.interpolate D id (fun a : ℂ => star a)
  have eig (A : End ℂ V) (v : ι → ℂ) (hv : LinearMap.toMatrix b b A = Matrix.diagonal v) (i j : ι) :
      ad ℂ _ A (mb (i,j)) = (v i - v j) • mb (i,j) := by
    apply e.injective
    change e ⁅A, mb (i,j)⁆ = _
    rw [e.map_lie]
    change _ = e.toLinearEquiv ((v i - v j) • mb (i,j))
    rw [map_smul]
    change ⁅e A, e (mb (i,j))⁆ = (v i - v j) • e (mb (i,j))
    have eh : e A = Matrix.diagonal v := hv
    have em : e (mb (i,j)) = Matrix.single i j 1 := by
      change e (e.symm ((Matrix.stdBasis ℂ ι ι) (i,j))) = _
      rw [e.apply_symm_apply, Matrix.stdBasis_eq_single]
    rw [eh, em, diagonal_lie_matrixUnit]
  have intp : aeval (ad ℂ _ H) q = ad ℂ _ S := by
    apply mb.ext
    rintro ⟨i,j⟩
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (eig H d hD i j), eig S _ hS i j]
    have hd : d i - d j ∈ D := Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
    have hq := Lagrange.eval_interpolate_at_node (fun a : ℂ => star a) (Set.injOn_id _) hd
    simp only [id_eq] at hq
    rw [show q.eval (d i - d j) = star (d i) - star (d j) from hq.trans (star_sub _ _)]
  have had := ad_mem_adjoin_of_isSemisimple comm hN hH
  have mem : ad ℂ _ S ∈ Algebra.adjoin ℂ {ad ℂ _ (N + H)} := by
    rw [← intp]
    apply (Algebra.adjoin_le (Set.singleton_subset_iff.mpr had))
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
  obtain ⟨p,hp⟩ := mem
  change aeval (ad ℂ _ (N + H)) p = ad ℂ _ S at hp
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  · refine ⟨p, ?_, hp⟩
    have h1 : ad ℂ _ (N + H) (1 : End ℂ V) = (0 : ℂ) • (1 : End ℂ V) := by
      simp [ad_apply, Ring.lie_def]
    have ev := Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) h1
    rw [hp] at ev
    have hz : (ad ℂ _ S) (1 : End ℂ V) = 0 := by simp [ad_apply, Ring.lie_def]
    rw [hz, ← Polynomial.coeff_zero_eq_eval_zero] at ev
    exact (smul_eq_zero.mp ev.symm).resolve_right one_ne_zero

end CatLib.LieTheory
