/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:14:18 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CharacterSpectrum
public import CatLib.Classification.RankFour.CubicMinimalMass
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient
public import CatLib.Classification.RankFour.FixedQuotientCategory
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Lower bounds for the reciprocal-square moment from specified Casimir roots -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory Matrix Polynomial CasimirSignBlocks SelfDualSphericalization CharacterProjector FusionCenter
open scoped Classical Matrix Polynomial

theorem Parameters.positive_casimir_factorization (P : Parameters) (assoc : Associative P.tensor) :
    ∃ f : Fin 4 → ℝ,(∀ i,0<f i) ∧ tensorCasimirPolynomial P.tensor=∏ i,(X-C (f i:ℂ)) := by
  let A (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := .of (fun j k => (P.tensor i j k:ℂ))
  have realTr i : (A i)ᴴ=(A i)ᵀ := by ext j k;simp [A,Matrix.conjTranspose_apply]
  have herm : (CasimirSignBlocks.casimir A).IsHermitian := by
    change (∑ i,A i*(A i)ᵀ)ᴴ=_
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [←realTr];exact Matrix.isHermitian_mul_conjTranspose_self _
  let f := herm.eigenvalues
  have poly : tensorCasimirPolynomial P.tensor=∏ i,(X-C (f i:ℂ)) := herm.charpoly_eq
  refine ⟨f,fun i => ?_,poly⟩
  have ev : (tensorCasimirPolynomial P.tensor).eval (f i:ℂ)=0 := by
    rw [poly,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨a,ha,eq⟩ := P.exists_character_of_casimir_root assoc _ ev
  have real : ∑ j,(a j).re^2=f i := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.ofReal_pow,ha.real] using eq
  rw [←real]
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨0,Finset.mem_univ _,by simp [ha.1]⟩

private theorem factor_moment (f : Fin 4 → ℝ) (positive : ∀ i,0<f i) :
    (reciprocalSquareMoment (∏ i,(X-C (f i:ℂ)))).re=∑ i,(1/f i)^2 := by
  rw [reciprocalSquareMoment_roots _ (fun i => by exact_mod_cast (positive i).ne')]
  rw [←Complex.ofReal_re (∑ i,(1/f i)^2)]
  simp [one_div]

private theorem factor_root {f : Fin 4 → ℝ} {z : ℝ}
    (root : (∏ i,(X-C (f i:ℂ))).eval (z:ℂ)=0) : ∃ i,f i=z := by
  rw [eval_prod] at root
  obtain ⟨i,_,eq⟩ := Finset.prod_eq_zero_iff.mp root
  exact ⟨i,Complex.ofReal_injective (sub_eq_zero.mp (by simpa using eq)).symm⟩

theorem Parameters.root_sq_le_moment (P : Parameters) (assoc : Associative P.tensor) {z : ℝ}
    (root : (tensorCasimirPolynomial P.tensor).eval (z:ℂ)=0) :
    (1/z)^2≤(reciprocalSquareMoment (tensorCasimirPolynomial P.tensor)).re := by
  obtain ⟨f,pos,poly⟩ := P.positive_casimir_factorization assoc
  rw [poly] at root ⊢
  obtain ⟨i,rfl⟩ := factor_root root
  rw [factor_moment f pos]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (1/f j)) (Finset.mem_univ i)

theorem Parameters.two_roots_sq_le_moment (P : Parameters) (assoc : Associative P.tensor) {z w : ℝ}
    (neq : z≠w) (rz : (tensorCasimirPolynomial P.tensor).eval (z:ℂ)=0)
    (rw' : (tensorCasimirPolynomial P.tensor).eval (w:ℂ)=0) :
    (1/z)^2+(1/w)^2≤(reciprocalSquareMoment (tensorCasimirPolynomial P.tensor)).re := by
  obtain ⟨f,pos,poly⟩ := P.positive_casimir_factorization assoc
  rw [poly] at rz rw' ⊢
  obtain ⟨i,rfl⟩ := factor_root rz
  obtain ⟨j,rfl⟩ := factor_root rw'
  have ne : i≠j := fun eq => neq (congrArg f eq)
  rw [factor_moment f pos]
  exact (Finset.sum_pair ne).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => sq_nonneg (1/f l)))

open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] FusionCenter.centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Central induction gives divisibility of the signed dimension by
every root of either sector, without a normalization of the rows. -/
theorem casimir_root_quotient_integral (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) {z : ℂ}
    (nz : z≠0) (root : (tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e)).eval z=0) :
    IsIntegral ℤ (signedSquaredDimension sd/z) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (CategoryTheory.Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center (Cover sd)))
  obtain ⟨χ,_,poly⟩ := cover_casimir_factorization sd e
  rw [poly,eval_prod] at root
  obtain ⟨i,_,eq⟩ := Finset.prod_eq_zero_iff.mp root
  have ratio : z=codegree (χ i)/2 := sub_eq_zero.mp (by simpa using eq)
  obtain ⟨X,hX⟩ := signed_codegree_quotient_dimension sd (χ i) nz (by linear_combination -2*ratio)
  rw [hX]
  exact pivotalDimension_isIntegral ℂ _ _

theorem ordinary_conjugate_casimir_root (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (τ : ℂ ≃+* ℂ) :
    (tensorCasimirPolynomial (ordinaryTensor e)).eval (τ (fusionGlobalFPDim (C:=C) ℂ:ℂ))=0 := by
  let P := Parameters.read (ordinaryTensor e)
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C:=C)
  let ρ := τ.toRingHom.comp (Complex.ofRealHom.comp χ)
  let a (i : Fin 4) := ρ (GrothendieckRing.of (e i).rep)
  have mass : ∑ i,a i^2=τ (fusionGlobalFPDim (C:=C) ℂ:ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos,Complex.ofReal_sum,map_sum,←e.sum_comp]
    simp [a,ρ]
  have c : P.IsCharacter a := by
    constructor
    · change ρ (GrothendieckRing.of (e 0).rep)=1
      rw [hu,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
    · intro i j
      change ρ _*ρ _=_
      rw [←map_mul,←GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ,←e.sum_comp]
      simp [P,read_ordinaryTensor sd e hu,ordinaryTensor,categoryTable,a,fusionMultiplicity,zsmul_eq_mul]
  rw [←mass,←read_ordinaryTensor sd e hu]
  exact Parameters.characterCasimir_root _ c

theorem signed_fixed_character_root (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) {s : ℤ} (sg : s=1 ∨ s= -1) {Q : FixedQuotient}
    (tab : signedTensor sd e=Q.tensor s) {r t : ℤ} (χ : Q.Character (r:ℂ) (t:ℂ)) :
    (tensorCasimirPolynomial (signedTensor sd e)).eval ((2+r^2+t^2:ℤ):ℂ)=0 := by
  let v : Fin 4 → ℂ := ![1,(s:ℂ),(r:ℂ),(t:ℂ)]
  let P := Parameters.read (signedTensor sd e)
  have c : P.IsCharacter v := ⟨rfl,fun i j => by
    change _=∑ k,((Parameters.read (signedTensor sd e)).tensor _ _ _:ℂ)*_
    rw [read_signedTensor sd e hu,tab];exact χ.tensor_product Q sg i j⟩
  have mass : ∑ i,v i^2=((2+r^2+t^2:ℤ):ℂ) := by
    rcases sg with rfl|rfl <;> norm_num [v,Fin.sum_univ_four]
  rw [←mass,←read_signedTensor sd e hu]
  exact Parameters.characterCasimir_root _ c

/-- The opposite sign of the fixed generator gives the codegree-two
character in the new numbering as well. -/
theorem signed_fixed_two_root (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) {s : ℤ} (sg : s=1 ∨ s= -1) {Q : FixedQuotient}
    (tab : signedTensor sd e=Q.tensor s) : (tensorCasimirPolynomial (signedTensor sd e)).eval 2=0 := by
  let v : Fin 4 → ℂ := ![1,-(s:ℂ),0,0]
  let P := Parameters.read (signedTensor sd e)
  have ch : P.IsCharacter v := by
    refine ⟨rfl,fun i j => ?_⟩
    change _=∑ k,((Parameters.read (signedTensor sd e)).tensor _ _ _:ℂ)*_
    rw [read_signedTensor sd e hu,tab]
    rcases sg with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
      norm_num [v,FixedQuotient.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val]
  have mass : ∑ i,v i^2=2 := by rcases sg with rfl|rfl <;> norm_num [v,Fin.sum_univ_four]
  rw [←mass,←read_signedTensor sd e hu]
  exact Parameters.characterCasimir_root _ ch

end CatLib.RankFour
