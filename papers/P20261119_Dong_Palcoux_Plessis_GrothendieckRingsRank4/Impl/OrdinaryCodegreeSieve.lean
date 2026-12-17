/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ActualDNumberFactor
public import CatLib.Classification.RankFour.CasimirDNumbers

/-! # Testing every irreducible ordinary formal-codegree factor

The finite list contains all monic nonconstant divisors. A divisor failing
Ostrik's criterion must therefore split as two smaller members of that list.
Testing integer polynomial values avoids polynomial arithmetic in the search.
-/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization Polynomial

def Factor.evalInt (F : Factor) (x : ℤ) : ℤ :=
  match F with
  | .lin a => x+a
  | .quad a b => (x+a)*x+b
  | .cub a b c => ((x+a)*x+b)*x+c
  | .quart q => q.evalInt x

theorem Factor.evalInt_eq (F : Factor) (x : ℤ) : F.evalInt x=F.polynomial.eval x := by
  cases F <;> simp [evalInt,polynomial,Coefficients.evalInt,Coefficients.polynomial] <;> ring

/-- Four distinct evaluation points distinguish monic polynomials of the
same degree up to four. The candidate lists contain only nonconstant factors. -/
def ordinaryCodegreeSieve (q : Coefficients) : Bool :=
  let fs := signedFactorCandidates q
  fs.all fun f => f.dNumber || fs.any fun g => fs.any fun h =>
    decide (g.degree+h.degree=f.degree) &&
      [0,1,2,3].all fun x => decide (f.evalInt x=g.evalInt x*h.evalInt x)

/-- Every positive-rooted quartic whose irreducible factors satisfy the
d-number criterion passes the executable test. -/
theorem ordinaryCodegreeSieve_of_irreducibles {q : Coefficients}
    (roots : ∀ z : ℂ, aeval z q.polynomial=0 → 0<z.re)
    (necessary : ∀ F ∈ signedFactorCandidates q, Irreducible F.polynomial → F.dNumber=true) :
    ordinaryCodegreeSieve q=true := by
  apply List.all_eq_true.mpr
  intro F mem
  by_cases irr : Irreducible F.polynomial
  · simp [necessary F mem irr]
  · have nz : F.polynomial≠1 := by
      intro eq
      have h := congrArg natDegree eq
      rw [F.natDegree,natDegree_one] at h
      cases F <;> simp [Factor.degree] at h
    rw [irreducible_of_monic F.monic nz] at irr
    push Not at irr
    obtain ⟨g,h,gm,hm,fact,gn,hn⟩ := irr
    have pos {p : ℤ[X]} (mon : p.Monic) (ne : p≠1) : 0<p.natDegree :=
      Nat.pos_of_ne_zero (fun e => ne (mon.natDegree_eq_zero.mp e))
    have div := signedFactorCandidates_sound mem
    obtain ⟨G,gmem,gv⟩ := signedFactorCandidates_complete gm (pos gm gn) (dvd_trans ⟨h,fact.symm⟩ div) roots
    obtain ⟨H,hmem,hv⟩ := signedFactorCandidates_complete hm (pos hm hn)
      (dvd_trans ⟨g,fact.symm.trans (mul_comm ..)⟩ div) roots
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    refine ⟨G,gmem,List.any_eq_true.mpr ⟨H,hmem,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩⟩
    · apply decide_eq_true
      rw [←G.natDegree,←H.natDegree,←F.natDegree,gv,hv,←fact,natDegree_mul gm.ne_zero hm.ne_zero]
    · apply List.all_eq_true.mpr
      intro x _
      apply decide_eq_true
      simp only [Factor.evalInt_eq,gv,hv,←fact,eval_mul]

/-- Every actual self-dual rank-four category passes the d-number sieve at
every unit-first numbering, irrespective of the size of the coefficients. -/
theorem category_ordinaryCodegreeSieve {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) :
    ordinaryCodegreeSieve (coefficients (Parameters.read (ordinaryTensor e)).casimir)=true := by
  obtain ⟨_,_,_,roots,_,_⟩ := actual_casimir_ostrik_factor sd e hu
  apply ordinaryCodegreeSieve_of_irreducibles
  · intro z hz
    rw [coefficients_polynomial] at hz
    exact (roots z (by rw [map_mul,hz,zero_mul])).1
  · intro F mem irr
    apply F.dNumber_iff_ostrik.mpr
    apply casimir_irreducible_ostrik sd e hu F.polynomial F.monic irr
    apply dvd_mul_of_dvd_left
    have div := signedFactorCandidates_sound mem
    rw [coefficients_polynomial] at div
    rw [←read_ordinaryTensor sd e hu,tensorCasimirPolynomial_parameters]
    exact Polynomial.map_dvd _ div

end Papers.Rank4
