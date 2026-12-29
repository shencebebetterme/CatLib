/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmetic
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCandidates
public import CatLib.Classification.RankFour.ThirdMomentBound
public import Mathlib.Analysis.Polynomial.Order

/-! # Testing the third moment at a large real conjugate -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.FusionCenter CatLib.SelfDualSphericalization CatLib.RankFour Polynomial
open scoped Polynomial
attribute [local instance] centerRigid

/-- A trial point near the largest root. The quotient of the third and second
power sums suggests the point. The actual certificate is direct evaluation
of the monic factor there. -/
def Factor.thirdTrial (h : Factor) : ℤ :=
  let (a,b,c) : ℤ × ℤ × ℤ := match h with
    | .lin a => (a,0,0)
    | .quad a b => (a,b,0)
    | .cub a b c => (a,b,c)
    | .quart q => (q.cubic,q.quadratic,q.linear)
  (-a^3+3*a*b-3*c) / (a^2-2*b)

/-- At a nonpositive value of a monic polynomial there is a real root at
least as large as the evaluation point. -/
private theorem large_conjugate (h : Factor) (L : ℤ) (eval : h.evalInt L≤0) :
    ∃ x : ℝ,(L:ℝ)≤x ∧ aeval (x:ℂ) h.polynomial=0 := by
  let f := h.polynomial.map (algebraMap ℤ ℝ)
  have fe : f.eval (L:ℝ)≤0 := by
    rw [Factor.evalInt_eq] at eval
    change (h.polynomial.map (algebraMap ℤ ℝ)).eval ((algebraMap ℤ ℝ) L)≤0
    rw [eval_map_apply]
    change ((h.polynomial.eval L:ℤ):ℝ)≤0
    exact_mod_cast eval
  have ex : ∃ x : ℝ, f.IsRoot x ∧ (L:ℝ)≤x := by
    by_contra! hn
    have all (x : ℝ) (xr : f.IsRoot x) : x < L := hn x xr
    exact (not_lt_of_ge fe) (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg all (by
      rw [(h.monic.map _).leadingCoeff];norm_num))
  obtain ⟨x,xr,lower⟩ := ex
  refine ⟨x,lower,?_⟩
  have zero : aeval x h.polynomial=0 := by
    rw [aeval_def,eval₂_eq_eval_map]
    exact xr
  change aeval ((algebraMap ℝ ℂ) x) h.polynomial=0
  rw [aeval_algebraMap_apply,zero,map_zero]

/-- Failure of this test rules out the corresponding global-dimension factor. -/
def passesThirdMoment (P : Parameters) (q : Coefficients) (h : Factor) : Bool :=
  let L := h.thirdTrial
  let gap := (36*q.rationalMoment-10)*(L:ℚ)-16
  !(decide (0<L ∧ h.evalInt L≤0 ∧ 0<gap ∧ P.thirdWeightNorm*(L:ℚ)<gap^2))

def thirdMomentTest (P : Parameters) : Bool :=
  let q := coefficients P.casimir
  (signedFactorCandidates q).any fun h => passesSphericalNorm q h && passesThirdMoment P q h

/-- In a spherical rank-four category some candidate must pass. -/
theorem category_thirdMomentTest {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    thirdMomentTest (Parameters.read (ordinaryTensor e))=true := by
  classical
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let P := Parameters.read (ordinaryTensor e)
  let q := coefficients P.casimir
  let G := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
  obtain ⟨h,mem,hpol,norm,_⟩ := actual_spherical_arithmetic_factor sd e hu p hs
  apply List.any_eq_true.mpr
  refine ⟨h,mem,Bool.and_eq_true_iff.mpr ⟨norm,?_⟩⟩
  simp only [passesThirdMoment,Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨lpos,trial,sign,gap⟩
  obtain ⟨x,xle,root⟩ := large_conjugate h h.thirdTrial trial
  rw [hpol] at root
  have gi : IsIntegral ℤ G := IsIntegral.sum _ (fun j _ => (pivotalDimension_isIntegral ℂ p j.rep).pow 2)
  obtain ⟨σ,hσ⟩ := exists_complex_lift_of_minpoly_root gi root
  obtain ⟨H,bnd,sq⟩ := spherical_third_moment_bound sd e hu p hs σ
  have moment : ((q.rationalMoment:ℚ):ℝ)=(reciprocalSquareMoment (tensorCasimirPolynomial P.tensor)).re := by
    have comp := congrArg Complex.re (CatLib.RankFour.Census.Coefficients.rationalMoment_complex P)
    simpa only [Complex.ratCast_re] using comp
  change (36*(reciprocalSquareMoment (tensorCasimirPolynomial P.tensor)).re-10)*(σ G).re-16≤H at bnd
  change H^2≤P.thirdWeightNorm*(σ G).re at sq
  rw [←moment,hσ,Complex.ofReal_re] at bnd
  rw [hσ,Complex.ofReal_re] at sq
  apply third_moment_contradiction (L:=(h.thirdTrial:ℝ)) (by exact_mod_cast lpos) xle bnd sq
  · exact_mod_cast sign
  · exact_mod_cast gap

end Papers.Rank4
