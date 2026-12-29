/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.SphericalArithmetic
public import CatLib.Classification.RankFour.Census.PerronBound
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryCodegreeSieve

/-! # Spherical global dimensions in the primitive ordinary census -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.FusionCenter CatLib.SelfDualSphericalization CatLib.RankFour Polynomial
open scoped Polynomial

/-- Trace of the roots of this monic factor, counted with multiplicity. -/
def Factor.rootTrace : Factor → ℤ
  | .lin a | .quad a _ | .cub a _ _ => -a
  | .quart q => -q.cubic

theorem Factor.rootTrace_eq (F : Factor) : F.rootTrace = -F.polynomial.nextCoeff := by
  have cc (z : ℤ) (k : ℕ) (hn : k≠0) : ((z:ℤ[X]).coeff k)=0 := by
    rw [←map_intCast (Polynomial.C : ℤ →+* ℤ[X]) z,coeff_C]
    simp [hn]
  cases F with
  | quart q => rw [rootTrace,Factor.polynomial,nextCoeff_quartic]
  | _ =>
    rw [Polynomial.nextCoeff_of_natDegree_pos (by simp [Factor.degree]),Factor.natDegree]
    simp [rootTrace,Factor.degree,Factor.polynomial,coeff_X_pow,cc]

/-- An integral quotient by each Casimir root imposes the norm test for
every monic divisor, even if that divisor has repeated factors. -/
def passesSphericalNorm (q : Coefficients) (h : Factor) : Bool :=
  dominatesNorms (h.degree,(h.evalInt 0).natAbs) (divisorKeys q)

/-- Keep just the constraint from the entire quartic for the first
pass through the arithmetic certificates. -/
def quarticNorm (q : Coefficients) (h : Factor) : Bool :=
  decide (q.constant.natAbs ^ h.degree ∣ (h.evalInt 0).natAbs ^ 4)

theorem quarticNorm_of_passes {q : Coefficients} {h : Factor}
    (all : passesSphericalNorm q h = true) : quarticNorm q h = true := by
  exact decide_eq_true (of_decide_eq_true (List.all_eq_true.mp all
    (4,q.constant.natAbs) (List.mem_cons_self)))

/-- Split a finite list of arithmetic certificates for independent kernel
reduction. Each slice has bounded evaluation depth and memory usage. -/
theorem check_parts {L : List Parameters} {test : Parameters → Bool} (n : ℕ)
    (a : (L.take n).all test = true) (b : (L.drop n).all test = true) :
    L.all test = true := by
  rw [← List.take_append_drop n L,List.all_append,a,b]
  rfl

/-- The first two twist moments, averaged over all embeddings of the
spherical dimension field. -/
def passesSphericalMoments (q : Coefficients) (h : Factor) : Bool :=
  let w := q.rationalMoment
  decide ((2*w-1)*h.rootTrace ≤ h.degree ∧ (9*w-31/10)*h.rootTrace ≤ 44*h.degree)

def sphericalArithmeticTest (P : Parameters) : Bool :=
  let q := coefficients P.casimir
  (signedFactorCandidates q).any fun h => passesSphericalNorm q h && passesSphericalMoments q h

/-- Summing an affine bound over all roots gives a bound on the trace. -/
theorem trace_affine_bound {f : ℤ[X]} (hf : f.Monic) {a b : ℝ}
    (le : ∀ z : ℂ, aeval z f=0 → a*z.re≤b) :
    a*(-f.nextCoeff:ℝ)≤b*f.natDegree := by
  let F := f.map (algebraMap ℤ ℂ)
  have tr := (IsAlgClosed.splits F).nextCoeff_eq_neg_sum_roots_of_monic (hf.map _)
  have next : F.nextCoeff=(f.nextCoeff:ℂ) := nextCoeff_map (Int.cast_injective (α:=ℂ)) _
  have re := congrArg Complex.re (next.symm.trans tr)
  simp only [Complex.intCast_re,Complex.neg_re] at re
  have card : F.roots.card=f.natDegree := (IsAlgClosed.splits F).natDegree_eq_card_roots.symm.trans
    (natDegree_map_eq_of_injective (Int.cast_injective (α:=ℂ)) _)
  have add (s : Multiset ℂ) (bound : ∀ z∈s,a*z.re≤b) : a*s.sum.re≤b*s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z xs ih =>
      rw [Multiset.sum_cons,Complex.add_re,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith only [bound z (Multiset.mem_cons_self ..),ih fun y hy => bound y (Multiset.mem_cons_of_mem hy)]
  have eq := add F.roots (fun z hz => le z (by
    simpa [aeval_def,eval₂_eq_eval_map] using (mem_roots (hf.map (algebraMap ℤ ℂ)).ne_zero).mp hz))
  rwa [←neg_eq_iff_eq_neg.mpr re,card] at eq

attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (CategoryTheory.Center C)] [Fintype (SimpleClass (CategoryTheory.Center C))]

/-- The minimal polynomial of the actual spherical global dimension passes
the complete divisor norm test and both averaged moment bounds. -/
theorem actual_spherical_arithmetic_factor (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical) :
    let G := ∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2
    let q := coefficients (Parameters.read (ordinaryTensor e)).casimir
    ∃ h ∈ signedFactorCandidates q,h.polynomial=minpoly ℤ G ∧
      passesSphericalNorm q h=true ∧ passesSphericalMoments q h=true := by
  classical
  intro G q
  let P := Parameters.read (ordinaryTensor e)
  let B := tensorCasimirPolynomial P.tensor
  let w := q.rationalMoment
  have poly : B=q.polynomial.map (Int.castRingHom ℂ) := by
    rw [show q=coefficients P.casimir from rfl,coefficients_polynomial]
    exact tensorCasimirPolynomial_parameters P
  have eval (z : ℂ) : aeval z q.polynomial=B.eval z := by rw [poly,aeval_def,eval₂_eq_eval_map];rfl
  have realW : (reciprocalSquareMoment B).re=(w:ℝ) := by
    have eq := congrArg Complex.re (CatLib.RankFour.Census.Coefficients.rationalMoment_complex P)
    simpa only [Complex.ratCast_re] using eq.symm
  have int : IsIntegral ℤ G := IsIntegral.sum _ fun j _ => (pivotalDimension_isIntegral ℂ p j.rep).pow 2
  have cn (σ : ℂ ≃ₐ[ℚ] ℂ) := spherical_conjugate_constraints sd e hu p hs σ
  have rootG : aeval G q.polynomial=0 := (eval G).trans (cn (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)).1
  have roots (z : ℂ) (hz : aeval z q.polynomial=0) : 0<z.re :=
    ((cn (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)).2.1 z ((eval z).symm.trans hz)).1
  obtain ⟨h,mem,hm⟩ := signedFactorCandidates_complete (minpoly.monic int) (minpoly.natDegree_pos int)
    (minpoly.isIntegrallyClosed_dvd int rootG) roots
  refine ⟨h,mem,hm,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro key hk
    obtain ⟨f,mon,div,deg,ct⟩ := divisorKeys_sound hk
    apply decide_eq_true
    have rootf (y : ℂ) (hy : aeval y f=0) : aeval y q.polynomial=0 := by
      obtain ⟨g,eq⟩ := div
      rw [eq,map_mul,hy,zero_mul]
    have nz : f.coeff 0≠0 := by
      intro zero
      have hz : aeval (0:ℂ) f=0 := by rw [←coeff_zero_eq_aeval_zero',zero,map_zero]
      simpa using roots 0 (rootf _ hz)
    have dvd := codegree_norm_dvd_of_integral_ratios h.monic mon nz fun x hx y hy => by
      rw [hm] at hx
      obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root int hx
      exact ((cn σ).2.1 y ((eval y).symm.trans (rootf y hy))).2
    simpa only [Factor.evalInt_eq,←coeff_zero_eq_eval_zero,deg,ct,Factor.natDegree] using dvd
  · apply decide_eq_true
    have all (z : ℂ) (hz : aeval z h.polynomial=0) :
        (2*(w:ℝ)-1)*z.re≤1 ∧ (9*(w:ℝ)-31/10)*z.re≤44 := by
      rw [hm] at hz
      obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root int hz
      have pair := (cn σ).2.2
      change (_*(reciprocalSquareMoment B).re-1)*(σ G).re≤1 ∧
        (_*(reciprocalSquareMoment B).re-31/10)*(σ G).re≤44 at pair
      rwa [realW] at pair
    have a := trace_affine_bound h.monic (fun z hz => (all z hz).1)
    have b := trace_affine_bound h.monic (fun z hz => (all z hz).2)
    rw [←Int.cast_neg,←h.rootTrace_eq,h.natDegree] at a b
    change (2*w-1)*h.rootTrace≤h.degree ∧ (9*w-31/10)*h.rootTrace≤44*h.degree
    constructor
    · rw [←Rat.cast_le (K:=ℝ)]
      push_cast
      linarith only [a]
    · rw [←Rat.cast_le (K:=ℝ)]
      push_cast
      linarith only [b]

end Papers.Rank4
