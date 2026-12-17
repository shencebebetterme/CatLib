/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:38:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TriangleDimension
public import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! # Independent operators detected by successive commutators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ}

theorem independent_of_commutators [Nontrivial V] (A : Fin (k+1) → End ℂ V) (base : A 0 = 1)
    (h : ∀ i, i ≠ 0 → ∃ X, ¬ Commute (A i) X ∧ ∀ j < i, Commute (A j) X) :
    LinearIndependent ℂ A := by
  rw [Fintype.linearIndependent_iff]
  intro c rel j
  by_contra ne
  let s := Finset.univ.filter fun i => c i ≠ 0
  have ns : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  let i := s.max' ns
  have nz := (Finset.mem_filter.mp (show i ∈ s from s.max'_mem ns)).2
  have before (l) (n : c l ≠ 0) : l ≤ i :=
    s.le_max' l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)
  by_cases z : i = 0
  · rw [Finset.sum_eq_single i] at rel
    · have az := (smul_eq_zero.mp rel).resolve_left nz
      rw [z,base] at az
      exact one_ne_zero az
    · intro l _ li
      have t : c l = 0 := by
        by_contra u
        exact li (le_antisymm (before l u) (by rw [z]; exact Fin.zero_le _))
      rw [t,zero_smul]
    simp
  obtain ⟨X,nc,comm⟩ := h i z
  have eq : ∑ l, c l • (A l * X - X * A l) = 0 := by
    simpa only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      smul_sub,Finset.sum_sub_distrib] using
      (show (∑ l, c l • A l) * X - X * (∑ l, c l • A l) = 0 by rw [rel,zero_mul,mul_zero,sub_zero])
  rw [Finset.sum_eq_single i] at eq
  · exact nc (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left nz))
  · intro l _ li
    by_cases e : c l = 0
    · rw [e,zero_smul]
    rw [(comm l (lt_of_le_of_ne (before l e) li)).eq,sub_self,smul_zero]
  simp

theorem diagonal_bound [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] (A : ι → End ℂ V)
    (ind : LinearIndependent ℂ A) (comm : Pairwise fun i j => Commute (A i) (A j))
    (per : ∀ i, ∃ m : ℕ, 0 < m ∧ A i ^ m = 1) : Fintype.card ι ≤ finrank ℂ V := by
  have semi (i) : (A i).IsFinitelySemisimple := by
    obtain ⟨m,hm,e⟩ := per i
    apply End.IsSemisimple.isFinitelySemisimple
    apply End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) (n := m) (Nat.cast_ne_zero.mpr hm.ne')
        one_ne_zero).squarefree
    simp [e]
  let E (χ : ι → ℂ) := ⨅ i, (A i).maxGenEigenspace (χ i)
  let S := ⋃ χ, (E χ : Set V)
  have span : Submodule.span ℂ S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq,E] using
      End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        A comm (fun i => End.iSup_maxGenEigenspace_eq_top _)
  obtain ⟨v,hv,total,independent⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let b := Basis.mk independent (le_of_eq (total.trans span).symm)
  choose χ hχ using fun i => Set.mem_iUnion.mp (hv i)
  have ev (i j) : A i (b j) = χ j i • b j := by
    have m : b j ∈ (A i).maxGenEigenspace (χ j i) :=
      (iInf_le (fun t => (A t).maxGenEigenspace (χ j t)) i) (by rw [show b j = v j by simp [b]]; exact hχ j)
    rw [(semi i).maxGenEigenspace_eq_eigenspace] at m
    exact End.mem_eigenspace_iff.mp m
  have li : LinearIndependent ℂ (fun i j => χ j i) := by
    rw [Fintype.linearIndependent_iff] at ind ⊢
    intro c hc
    apply ind
    apply b.ext
    intro j
    have z : ∑ i, c i * χ j i = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc j
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,ev,smul_smul,← Finset.sum_smul,z,zero_smul,LinearMap.zero_apply]
  exact (show Fintype.card ι ≤ finrank ℂ (Submodule.span ℂ S) by
    simpa using li.fintype_card_le_finrank).trans (Submodule.finrank_le _)

end CatLib.Frobenius.External.Motion
