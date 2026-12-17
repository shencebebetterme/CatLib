/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.DivisorKeys
public import CatLib.Classification.RankFour.CasimirMomentBridge
public import CatLib.FusionCategory.Sphericalization.DimensionField
public import CatLib.FusionCategory.Dimension.GlobalDNumber
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Categorical norm divisibility in Lemma 12.1

The actual signed dimension character picks out a monic factor of the
signed Casimir. Ratios of each of its conjugates to every ordinary and
signed root are algebraic integers by central induction.
-/

@[expose] public section
noncomputable section

namespace Papers.Rank4

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.RankFour
open CatLib.FusionCenter CatLib.SelfDualSphericalization CatLib.CharacterProjector
open Polynomial Matrix
open scoped Polynomial Matrix Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

include hu in
private theorem signedCasimir_root :
    (tensorCasimirPolynomial (signedTensor sd e)).eval (signedSquaredDimension sd) = 0 := by
  let a (i : Fin 4) := positiveLiftDimension sd (e i)
  let M (k : Fin 4) := Matrix.of (fun i j => (signedTensor sd e k i j : ℂ))
  have eig (k) : M k *ᵥ a = a k • a := by
    funext i
    change ∑ j, (signedCoefficient sd (e k) (e i) (e j) : ℂ)*positiveLiftDimension sd (e j) = _
    rw [e.sum_comp (fun l => (signedCoefficient sd (e k) (e i) l : ℂ) * positiveLiftDimension sd l)]
    exact (positiveLiftDimension_mul sd _ _).symm
  have tr (k) : (M k)ᵀ = M k := by
    ext i j
    exact congrArg Int.cast (signedCoefficient_swap_last sd (e k) (e j) (e i))
  have val : (∑ i, a i ^ 2) = signedSquaredDimension sd := e.sum_comp (fun i => positiveLiftDimension sd i ^ 2)
  let A := CasimirSignBlocks.casimir M
  have cas : A *ᵥ a = signedSquaredDimension sd • a := by
    simp only [A,CasimirSignBlocks.casimir,tr,Matrix.sum_mulVec,← Matrix.mulVec_mulVec,eig,
      Matrix.mulVec_smul,smul_smul]
    simp only [← pow_two,← Finset.sum_smul,val]
  have nz : a ≠ 0 := by
    intro h
    have hz := congrFun h 0
    simp [a,hu,positiveLiftDimension_unit] at hz
  have ev : Module.End.HasEigenvector A.mulVecLin (signedSquaredDimension sd) a :=
    ⟨Module.End.mem_eigenspace_iff.mpr cas,nz⟩
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
    (Module.End.hasEigenvalue_of_hasEigenvector ev)
  rw [Matrix.charpoly_mulVecLin] at root
  exact root

/-- At every root of the two Casimirs the quotient by a conjugate of the
signed global dimension is tested with the denominator held fixed. -/
private theorem casimir_roots (y : ℂ)
    (root : (tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e)).eval y = 0) :
    0 < y.re ∧ y.im = 0 ∧ ∀ σ : ℂ ≃ₐ[ℚ] ℂ, IsIntegral ℤ (σ (signedSquaredDimension sd)/y) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  obtain ⟨χ,_,poly⟩ := cover_casimir_factorization sd e
  rw [poly,Polynomial.eval_prod] at root
  obtain ⟨i,_,ri⟩ := Finset.prod_eq_zero_iff.mp root
  have eq : y = codegree (χ i)/2 := sub_eq_zero.mp (by simpa using ri)
  have dual (j : SimpleClass (Cover sd)) :
      χ i (GrothendieckRing.of (j.repᘁ : Cover sd)) = χ i (GrothendieckRing.of j.rep) :=
    congrArg _ (GrothendieckRing.of_iso (cover_selfDual sd j.rep).some.symm)
  obtain ⟨pos,real⟩ := InducedUnit.codegree_positive (χ i) dual
  have hy : 0 < y.re := by rw [eq,Complex.div_ofNat_re]; positivity
  have yn : y ≠ 0 := fun h => by simp [h] at hy
  refine ⟨hy,by simp [eq,Complex.div_ofNat_im,real],fun σ => ?_⟩
  let ψ := σ.symm.toRingEquiv.toRingHom.comp (χ i)
  have cg : codegree ψ = σ.symm (codegree (χ i)) := by simp [ψ,codegree]
  have num : codegree ψ = 2*σ.symm y := by rw [cg,eq,map_div₀,map_ofNat]; ring
  obtain ⟨Y,hY⟩ := signed_codegree_quotient_dimension sd ψ ((_root_.map_ne_zero _).mpr yn) num
  have int := (pivotalDimension_isIntegral ℂ (coverPivotal sd) Y).map (σ.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (σ (pivotalDimension ℂ (coverPivotal sd) Y)) at int
  rwa [← hY,map_div₀,AlgEquiv.apply_symm_apply] at int

include hu in
/-- The categorical content of the joint norm filter. The distinguished
factor works simultaneously for all monic integral divisors, including
products of irreducibles. -/
theorem actual_casimir_ostrik_factor :
    let n := Parameters.read (ordinaryTensor e)
    let p := Parameters.read (signedTensor sd e)
    let g := minpoly ℤ (signedSquaredDimension sd)
    g.Monic ∧ 0 < g.natDegree ∧ g ∣ p.casimir.charpoly ∧
      (∀ y : ℂ, aeval y (n.casimir.charpoly*p.casimir.charpoly) = 0 → 0 < y.re ∧ y.im = 0) ∧
      OstrikCoefficientCriterion g ∧
      ∀ f : ℤ[X], f.Monic → f ∣ n.casimir.charpoly*p.casimir.charpoly →
        (f.coeff 0).natAbs^g.natDegree ∣ (g.coeff 0).natAbs^f.natDegree := by
  intro n p
  let E := signedSquaredDimension sd
  have toPoly (t : Parameters) (z : ℂ) : aeval z t.casimir.charpoly =
      (tensorCasimirPolynomial t.tensor).eval z := by
    rw [tensorCasimirPolynomial_parameters,aeval_def,eval₂_eq_eval_map]
    rfl
  have r : aeval E p.casimir.charpoly = 0 := by
    rw [toPoly,show p.tensor = _ from read_signedTensor sd e hu]
    exact signedCasimir_root sd e hu
  have integral : IsIntegral ℤ E := ⟨_,p.casimir.charpoly_monic,r⟩
  let g := minpoly ℤ E
  have roots (z : ℂ) (hz : aeval z (n.casimir.charpoly*p.casimir.charpoly) = 0) := by
    rw [map_mul,toPoly,toPoly,show n.tensor = _ from read_ordinaryTensor sd e hu,
      show p.tensor = _ from read_signedTensor sd e hu] at hz
    exact casimir_roots sd e z (by simpa only [eval_mul] using hz)
  have van {f : ℤ[X]} (div : f ∣ n.casimir.charpoly*p.casimir.charpoly) {z : ℂ}
      (h : aeval z f = 0) : aeval z (n.casimir.charpoly*p.casimir.charpoly) = 0 := by
    obtain ⟨k,hk⟩ := div
    simp [hk,h]
  have nz {f : ℤ[X]} (div : f ∣ n.casimir.charpoly*p.casimir.charpoly) : f.coeff 0 ≠ 0 := by
    intro zero
    have v : aeval (0 : ℂ) f = 0 := by simp [aeval_def,eval₂_at_zero,zero]
    exact (lt_irrefl 0) (roots 0 (van div v)).1
  have quot {f : ℤ[X]} (div : f ∣ n.casimir.charpoly*p.casimir.charpoly)
      (x : ℂ) (hx : aeval x g = 0) (y : ℂ) (hy : aeval y f = 0) : IsIntegral ℤ (x/y) := by
    obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root integral hx
    exact (roots y (van div hy)).2.2 σ
  have gd : g ∣ p.casimir.charpoly := minpoly.isIntegrallyClosed_dvd integral r
  exact ⟨minpoly.monic integral,minpoly.natDegree_pos integral,gd,
    fun z hz => ⟨(roots z hz).1,(roots z hz).2.1⟩,
    signedSquaredDimension_ostrik sd,
    fun f hf df => codegree_norm_dvd_of_integral_ratios (minpoly.monic integral) hf (nz df) (quot df)⟩

include hu in
/-- The cheaper trace test used in the large census is the first
coefficient divisibility of the distinguished minimal polynomial. -/
theorem actual_casimir_norm_factor :
    let n := Parameters.read (ordinaryTensor e)
    let p := Parameters.read (signedTensor sd e)
    ∃ g : ℤ[X], g.Monic ∧ 0 < g.natDegree ∧ g ∣ p.casimir.charpoly ∧
      (∀ y : ℂ, aeval y (n.casimir.charpoly*p.casimir.charpoly) = 0 → 0 < y.re ∧ y.im = 0) ∧
      (g.coeff 0).natAbs ∣ (-g.nextCoeff).natAbs^g.natDegree ∧
      ∀ f : ℤ[X], f.Monic → f ∣ n.casimir.charpoly*p.casimir.charpoly →
        (f.coeff 0).natAbs^g.natDegree ∣ (g.coeff 0).natAbs^f.natDegree := by
  let g := minpoly ℤ (signedSquaredDimension sd)
  obtain ⟨mon,deg,div,roots,criterion,norm⟩ := actual_casimir_ostrik_factor sd e hu
  obtain ⟨z,hz⟩ := criterion 1 (by decide) deg
  refine ⟨g,mon,deg,div,roots,⟨z.natAbs,?_⟩,norm⟩
  simpa [g,Int.natAbs_mul,nextCoeff_of_natDegree_pos deg] using congrArg Int.natAbs hz

private theorem jointNormTest_of_factors (R S : Coefficients)
    (g : ℤ[X]) (hg : g.Monic) (deg : 0 < g.natDegree) (div : g ∣ S.polynomial)
    (roots : ∀ y : ℂ, aeval y (R.polynomial*S.polynomial) = 0 → 0 < y.re ∧ y.im = 0)
    (norm : ∀ f : ℤ[X], f.Monic → f ∣ R.polynomial*S.polynomial →
      (f.coeff 0).natAbs^g.natDegree ∣ (g.coeff 0).natAbs^f.natDegree) :
    jointNormTest R S = true := by
  apply (jointNormTest_iff R S).mpr
  refine ⟨(g.natDegree,(g.coeff 0).natAbs),divisorKeys_complete hg deg div
    (fun z hz => (roots z (by rw [map_mul,hz,mul_zero])).1),?_⟩
  intro key hk
  have lift (q : Coefficients) (dv : q.polynomial ∣ R.polynomial*S.polynomial)
      (hkey : key ∈ divisorKeys q) : key.2^g.natDegree ∣ (g.coeff 0).natAbs^key.1 := by
    obtain ⟨f,hf,df,d,c⟩ := divisorKeys_sound hkey
    rw [← d,← c]
    exact norm f hf (df.trans dv)
  rcases List.mem_append.mp hk with a|b
  · exact lift R (dvd_mul_right _ _) a
  · exact lift S (dvd_mul_left _ _) b

include hu in
/-- The executable norm test accepts the Casimirs of every actual self-dual
rank-four category, in any unit-first numbering and without a dimension cutoff. -/
theorem actual_jointNormTest :
    jointNormTest (coefficients (Parameters.read (ordinaryTensor e)).casimir)
      (coefficients (Parameters.read (signedTensor sd e)).casimir) = true := by
  let n := Parameters.read (ordinaryTensor e)
  let p := Parameters.read (signedTensor sd e)
  let R := coefficients n.casimir
  let S := coefficients p.casimir
  have r : R.polynomial = n.casimir.charpoly := coefficients_polynomial _
  have s : S.polynomial = p.casimir.charpoly := coefficients_polynomial _
  obtain ⟨g,hg,deg,div,roots,_,norm⟩ := actual_casimir_norm_factor sd e hu
  apply jointNormTest_of_factors R S g hg deg
  · rw [s]; exact div
  · rw [r,s]; exact roots
  · rw [r,s]; exact norm

end Papers.Rank4
