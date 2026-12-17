/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:23:28 +08:00
-/
module

public import CatLib.Classification.RankFour.CasimirRootMoments
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Labeling a quadratic pair in the Casimir spectrum

Two distinct characters have independent eigenvectors for the Casimir.
When their codegrees coincide the common root therefore occurs at least
twice. The remaining two slots then record the complementary orbit with
its multiplicity.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open Matrix Polynomial Module.End
open scoped Classical Matrix

/-- Distinct normalized characters with equal codegree supply two
independent vectors in the same Casimir eigenspace. -/
theorem two_le_multiplicity {P : Parameters} {a b : Fin 4 → ℂ}
    (ca : P.IsCharacter a) (cb : P.IsCharacter b) (diff : a≠b) {z : ℂ}
    (ma : ∑ i,a i^2=z) (mb : ∑ i,b i^2=z) :
    2≤(tensorCasimirPolynomial P.tensor).rootMultiplicity z := by
  let A (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := .of (fun j k => (P.tensor i j k:ℂ))
  let B := CasimirSignBlocks.casimir A
  let V := eigenspace B.toLin' z
  have sy i : (A i)ᵀ=A i := by
    ext j k
    change (P.tensor i k j:ℂ)=_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have ev {d : Fin 4 → ℂ} (c : P.IsCharacter d) (m : ∑ i,d i^2=z) : d∈V := by
    apply mem_eigenspace_iff.mpr
    have single (i) : A i *ᵥ d=d i • d := funext fun j => (c.2 i j).symm
    change (∑ i,A i*(A i)ᵀ) *ᵥ d=z • d
    rw [←m,Finset.sum_smul,Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [sy,←Matrix.mulVec_mulVec,single,Matrix.mulVec_smul,single,smul_smul,pow_two]
  let v : Fin 2 → V := ![⟨a,ev ca ma⟩,⟨b,ev cb mb⟩]
  have indep : LinearIndependent ℂ v := by
    apply (linearIndependent_fin2).mpr
    constructor
    · intro h
      have eq := congrArg (fun v : V => (v:Fin 4 → ℂ) 0) h
      change b 0=0 at eq
      rw [cb.1] at eq
      exact one_ne_zero eq
    · intro c same
      have eq : c • b=a := congrArg Subtype.val same
      have cv := congrFun eq 0
      change c*b 0=a 0 at cv
      rw [ca.1,cb.1,mul_one] at cv
      subst c
      exact diff (by simpa using eq.symm)
  have size := indep.fintype_card_le_finrank
  have le := LinearMap.finrank_eigenspace_le B.toLin' z
  rw [Matrix.charpoly_toLin'] at le
  exact (show 2≤Module.finrank ℂ V from size).trans le

private theorem label_pair {i j : Fin 4} (diff : i≠j) :
    ∃ w : Fin 4 ≃ Fin 4, w 0=i ∧ w 1=j := by
  let v := Equiv.swap 0 i
  let k := v.symm j
  have v0 : v 0=i := Equiv.swap_apply_left ..
  have kn : k≠0 := by intro h; exact diff (v0.symm.trans ((congrArg v h.symm).trans (v.apply_symm_apply j)))
  let w := (Equiv.swap 1 k).trans v
  exact ⟨w,by change v (Equiv.swap 1 k 0)=i;rw [Equiv.swap_apply_of_ne_of_ne (by decide) kn.symm,v0],
    by change v (Equiv.swap 1 k 1)=j;rw [Equiv.swap_apply_left];exact v.apply_symm_apply j⟩

/-- An actual real factorization with two specified characters first,
including an equal pair of formal codegrees. -/
theorem factorization_with_pair (P : Parameters) (assoc : Associative P.tensor) {a b : Fin 4 → ℂ}
    (ca : P.IsCharacter a) (cb : P.IsCharacter b) (diff : a≠b) {z w : ℝ}
    (ma : ∑ i,a i^2=(z:ℂ)) (mb : ∑ i,b i^2=(w:ℂ)) :
    ∃ f : Fin 4 → ℝ,(∀ i,0<f i) ∧ f 0=z ∧ f 1=w ∧
      tensorCasimirPolynomial P.tensor=∏ i,(X-C (f i:ℂ)) := by
  obtain ⟨f,pos,poly⟩ := P.positive_casimir_factorization assoc
  have present {v : Fin 4 → ℂ} {s : ℝ} (c : P.IsCharacter v) (mass : ∑ i,v i^2=(s:ℂ)) : ∃ j,f j=s := by
    have rt := P.characterCasimir_root c
    rw [mass,poly,eval_prod] at rt
    obtain ⟨j,_,eq⟩ := Finset.prod_eq_zero_iff.mp rt
    exact ⟨j,Complex.ofReal_injective (sub_eq_zero.mp (by simpa using eq)).symm⟩
  obtain ⟨i,j,ne,zi,wj⟩ : ∃ i j,i≠j ∧ f i=z ∧ f j=w := by
    by_cases same : z=w
    · subst w
      have many := two_le_multiplicity ca cb diff ma mb
      rw [poly,←count_roots] at many
      have roots : (∏ i,(X-C (f i:ℂ))).roots=Finset.univ.val.map (fun i => (f i:ℂ)) := by
        convert roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => (f i:ℂ))) using 2
        simp [Finset.prod]
      rw [roots,Multiset.count_map,←Finset.filter_val] at many
      obtain ⟨i,j,hi,hj,ne⟩ := Finset.one_lt_card_iff.mp many
      exact ⟨i,j,ne,Complex.ofReal_injective (Finset.mem_filter.mp hi).2.symm,
        Complex.ofReal_injective (Finset.mem_filter.mp hj).2.symm⟩
    · obtain ⟨i,hi⟩ := present ca ma
      obtain ⟨j,hj⟩ := present cb mb
      exact ⟨i,j,fun eq => same (hi.symm.trans ((congrArg f eq).trans hj)),hi,hj⟩
  obtain ⟨v,h0,h1⟩ := label_pair ne
  exact ⟨f ∘ v,fun l => pos _,(congrArg f h0).trans zi,(congrArg f h1).trans wj,
    poly.trans (Equiv.prod_comp v _).symm⟩

end CatLib.RankFour.Parameters
