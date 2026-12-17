/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:56:45 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicCharacter
public import CatLib.Classification.RankFour.CasimirNormalization
public import CatLib.FusionCategory.Sphericalization.IntrinsicPolynomial
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Character rows for every root of the rank-four Casimir

The four multiplication matrices commute and are Hermitian. Every common
eigenvector is a scalar multiple of its character row, since its unit
coordinate determines all the others. The spectral decomposition therefore
recovers a character for every root, including repeated roots.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open Matrix Polynomial Module.End CasimirSignBlocks
open scoped Classical Matrix

/-- The formal codegree of any character is a root of the Casimir polynomial. -/
theorem characterCasimir_root (P : Parameters) {d : Fin 4 → ℂ}
    (c : P.IsCharacter d) : (tensorCasimirPolynomial P.tensor).eval (∑ i,d i^2)=0 := by
  have eq : P.casimir=IntrinsicSphericalization.signedSquareMatrix P.tensor := by
    unfold Parameters.casimir IntrinsicSphericalization.signedSquareMatrix
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  rw [tensorCasimirPolynomial_parameters,eq,←eval₂_eq_eval_map]
  exact IntrinsicSphericalization.character_aeval_squareMatrix _ d
    (fun z => one_ne_zero (c.1.symm.trans (congrFun z 0))) c.2

/-- Every Casimir root of an associative table is the formal codegree of a character. -/
theorem exists_character_of_casimir_root (P : Parameters) (assoc : Associative P.tensor)
    (z : ℂ) (root : (tensorCasimirPolynomial P.tensor).eval z=0) :
    ∃ a : Fin 4 → ℂ,P.IsCharacter a ∧ ∑ i,a i^2=z := by
  let A (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun j k => (P.tensor i j k:ℂ))
  let T (i : Fin 4) := (A i).toEuclideanLin
  have sym (i j k) : P.tensor i j k=P.tensor i k j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have swap (i j k) : P.tensor i j k=P.tensor j i k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have herm (i) : (T i).IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ext j k
    simp [A,Matrix.conjTranspose_apply,sym i k j]
  have comm (i j) : Commute (T i) (T j) := by
    apply (Commute.map _ (Matrix.toLpLinAlgEquiv 2).toAlgHom)
    change A i*A j=A j*A i
    ext l k
    simp only [A,Matrix.mul_apply,Matrix.of_apply]
    have h := assoc i l j k
    change (∑ w, P.tensor i l w*P.tensor w j k) = ∑ w, P.tensor l j w*P.tensor i w k at h
    simp_rw [swap l j,fun w => swap w j k] at h
    exact_mod_cast h
  let B := (CasimirSignBlocks.casimir A).toEuclideanLin
  have ev : HasEigenvalue B z := by
    apply (hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    change ((Matrix.toLpLin 2 2 (CasimirSignBlocks.casimir A)).charpoly).eval z=0
    rw [Matrix.toLpLin_eq_toLin,Matrix.charpoly_toLin]
    exact root
  obtain ⟨v,hv,vn⟩ := ev.exists_hasEigenvector
  let L := B-z • LinearMap.id
  have Ln : L v=0 := by simp [L,mem_eigenspace_iff.mp hv]
  have total := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute herm (fun i j _ => comm i j)
  by_contra! absent
  have onto : LinearMap.range L=⊤ := by
    apply top_unique
    rw [←total]
    refine iSup_le (fun a w hw => ?_)
    by_cases wz : w=0
    · subst w; exact Submodule.zero_mem _
    have eigen i : T i w=a i • w := mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw i)
    have coord i j : ∑ k, (P.tensor i j k:ℂ)*w k=a i*w j := by
      exact congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v j) (eigen i)
    have row (i k : Fin 4) : P.tensor i 0 k=if i=k then 1 else 0 := by fin_cases i <;> fin_cases k <;> rfl
    have val (i) : w i=a i*w 0 := by simpa [row] using coord i 0
    have un : w 0≠0 := by
      intro zero
      exact wz (by ext i; simp [val i,zero])
    have char : P.IsCharacter a := by
      constructor
      · exact mul_right_cancel₀ un (by rw [one_mul];exact (val 0).symm)
      · intro i j
        apply mul_right_cancel₀ un
        calc
          a i*a j*w 0 = a i*w j := by rw [mul_assoc,←val]
          _ = ∑ k,(P.tensor i j k:ℂ)*w k := (coord i j).symm
          _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,←val]
    have sy (i) : (A i)ᵀ=A i := by ext j k; exact congrArg Int.cast (sym i k j)
    have act : B w=(∑ i,a i^2) • w := by
      change (Matrix.toLpLin 2 2 (∑ i,A i*(A i)ᵀ)) w=_
      simp only [sy,map_sum,LinearMap.sum_apply,Matrix.toLpLin_mul_same,LinearMap.comp_apply]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by change T i (T i w)=_; rw [eigen,map_smul,eigen,smul_smul,pow_two]
    have diff : (∑ i,a i^2)-z≠0 := sub_ne_zero.mpr (absent a char)
    refine ⟨((∑ i,a i^2)-z)⁻¹ • w,?_⟩
    rw [map_smul]
    change _ • (B w-z • w)=w
    rw [act,←sub_smul,smul_smul,inv_mul_cancel₀ diff,one_smul]
  have inj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp onto)
  exact vn (inj (Ln.trans (map_zero L).symm))

end CatLib.RankFour.Parameters
