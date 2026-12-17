/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:13:46 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

/-! # Flat spectra and Plancherel at a cyclic basis vector -/
@[expose] public section
noncomputable section
namespace CatLib
open Matrix
open scoped Classical ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem gram_column (A : Matrix I I ℂ) (e : I) :
    (Aᴴ*A) e e=((∑ i,‖A i e‖^2:ℝ):ℂ) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self,Complex.star_def]

/-- If a normal operator has at most as many nonzero eigenvalues as a
given list of flat modes, Parseval at one full-support column forces every
mode to be flat. -/
theorem flat_spectrum_of_vacuum (U P : Matrix I I ℂ) (hU : Uᴴ*U=1) (e : I)
    (full : ∀ i,U i e≠0) (eigenvalues : I → ℂ) (diag : U*P=diagonal eigenvalues*U)
    (g : ℂ) (modes : I → I) (flat : ∀ i,‖eigenvalues (modes i)‖=‖g‖) (gn : g≠0)
    (rank : P.rank≤(Finset.univ.image modes).card) (norm : ∑ i,‖P i e‖^2=‖g‖^2) :
    Pᴴ*P=((‖g‖^2:ℝ):ℂ) • (1:Matrix I I ℂ) := by
  classical
  have unit : IsUnit U := ⟨⟨U,Uᴴ,mul_eq_one_comm.mp hU,hU⟩,rfl⟩
  have rk : (diagonal eigenvalues).rank=P.rank := by
    calc
      _ = (diagonal eigenvalues*U).rank := (Matrix.rank_mul_eq_left_of_isUnit_det U _
        (U.isUnit_iff_isUnit_det.mp unit)).symm
      _ = (U*P).rank := congrArg Matrix.rank diag.symm
      _ = _ := Matrix.rank_mul_eq_right_of_isUnit_det U _ (U.isUnit_iff_isUnit_det.mp unit)
  let used := Finset.univ.image modes
  let nz := Finset.univ.filter fun i => eigenvalues i≠0
  have count : nz.card=P.rank := by simpa [nz,Matrix.rank_diagonal,Fintype.card_subtype] using rk
  have sub : used⊆nz := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro zero
    have eq := flat i
    rw [zero,norm_zero] at eq
    exact gn (norm_eq_zero.mp eq.symm)
  have eq : used=nz := Finset.eq_of_subset_of_card_le sub (count ▸ rank)
  have small (i) : ‖eigenvalues i‖≤‖g‖ := by
    by_cases hi : eigenvalues i=0
    · simp [hi]
    · have hn : i∈used := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hn
      exact (flat a).le
  have gram : (U*P)ᴴ*(U*P)=Pᴴ*P := by
    rw [conjTranspose_mul,Matrix.mul_assoc Pᴴ Uᴴ,←Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]
  have parseval : (∑ i,‖eigenvalues i‖^2*‖U i e‖^2)=‖g‖^2 := by
    have s := congrArg (fun A : Matrix I I ℂ => A e e) gram
    change ((U*P)ᴴ*(U*P)) e e=(Pᴴ*P) e e at s
    rw [gram_column,gram_column,diag,norm] at s
    simpa only [Matrix.diagonal_mul,norm_mul,mul_pow] using Complex.ofReal_injective s
  have vacuum : ∑ i,‖U i e‖^2=1 := by
    have s := gram_column U e
    rw [hU,Matrix.one_apply_eq] at s
    exact_mod_cast s.symm
  have same : ∀ i,‖eigenvalues i‖^2=‖g‖^2 := by
    have equal : (∑ i,‖eigenvalues i‖^2*‖U i e‖^2)=∑ i,‖g‖^2*‖U i e‖^2 := by
      rw [parseval,←Finset.mul_sum,vacuum,mul_one]
    have le (i : I) (_ : i∈Finset.univ) : ‖eigenvalues i‖^2*‖U i e‖^2≤‖g‖^2*‖U i e‖^2 :=
      mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (small i)) (sq_nonneg _)
    intro i
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (full i)))
      ((Finset.sum_eq_sum_iff_of_le le).mp equal i (Finset.mem_univ i))
  have dd : (diagonal eigenvalues)ᴴ*diagonal eigenvalues=((‖g‖^2:ℝ):ℂ) • (1:Matrix I I ℂ) := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    change star (eigenvalues i)*eigenvalues i=((‖g‖^2:ℝ):ℂ)
    rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,same]
  rw [←gram,diag,conjTranspose_mul]
  calc (Uᴴ*(diagonal eigenvalues)ᴴ)*(diagonal eigenvalues*U)=Uᴴ*((diagonal eigenvalues)ᴴ*diagonal eigenvalues)*U := by simp only [Matrix.mul_assoc]
       _=_ := by rw [dd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hU]

/-- Diagonal phase changes and row permutations preserve the scalar
Gram-matrix identity. -/
theorem gram_of_phase_permutation (P S : Matrix I I ℂ) (p : I ≃ I)
    (u v : I → ℂ) (hu : ∀ i,‖u i‖=1) (hv : ∀ i,‖v i‖=1)
    (rel : ∀ i j,P i j=u i*v j*S (p i) j) (D : ℂ) (gram : Pᴴ*P=D • (1:Matrix I I ℂ)) :
    Sᴴ*S=D • (1:Matrix I I ℂ) := by
  have phase {x : ℂ} (h : ‖x‖=1) : star x*x=1 := by
    rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,h];norm_num
  ext j k
  have eq : (Pᴴ*P) j k=(star (v j)*v k)*(Sᴴ*S) j k := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,rel,star_mul]
    rw [←p.sum_comp (fun i => star (S i j)*S i k)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (star (S (p i) j)*S (p i) k*star (v j)*v k)*(phase (hu i))
  rw [gram] at eq
  by_cases same : j=k
  · subst k
    rw [phase (hv j),one_mul] at eq
    exact eq.symm
  · simp only [Matrix.smul_apply,Matrix.one_apply_ne same,smul_zero] at eq ⊢
    have nz i : v i≠0 := fun z => by have h := hv i;rw [z,norm_zero] at h;norm_num at h
    exact (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero (star_ne_zero.mpr (nz _)) (nz _))

end CatLib
