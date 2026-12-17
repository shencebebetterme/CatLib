/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalGram
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCandidates
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryCodegreeSieve

/-! # Arithmetic for the positive pivotal census

The arithmetic sieve recognizes the same monic factors as the general search.
For unequal quadratic traces the two constants satisfy a linear equation, so
exact division determines both constants.
-/

@[expose] public section
namespace Papers.Rank4
open CatLib.RankFour

/-- Quadratic divisors with first trace u. -/
def quadraticFactorsAt (q : Coefficients) (u : ℤ) : List Factor :=
  let v := -q.cubic-u
  let b := q.quadratic-u*v
  if v=u then (quadraticSplits q u).map fun pair => .quad pair.1.1 pair.1.2
  else
    let n := -q.linear-u*b
    let c := n/(v-u)
    if (v-u)*c=n ∧ c*(b-c)=q.constant then [.quad (-u) c] else []

theorem mem_quadraticFactorsAt {q : Coefficients} {u : ℤ} {F : Factor} :
    F ∈ quadraticFactorsAt q u ↔ F ∈ (quadraticSplits q u).map (fun pair => .quad pair.1.1 pair.1.2) := by
  unfold quadraticFactorsAt
  dsimp only
  split
  · rfl
  rename_i ne
  have nz : -q.cubic-u-u ≠ 0 := sub_ne_zero.mpr ne
  simp only [quadraticSplits,List.mem_map,List.mem_filter,mem_quadraticEntries,decide_eq_true_eq]
  constructor
  · intro h
    split at h
    next ok =>
      simp only [List.mem_singleton] at h
      subst F
      refine ⟨_,⟨_,⟨ok.2,?_⟩,rfl⟩,rfl⟩
      linear_combination ok.1
    next => simp at h
  · rintro ⟨_,⟨c,⟨prod,lin⟩,rfl⟩,rfl⟩
    have eqn : (-q.cubic-u-u)*c = -q.linear-u*(q.quadratic-u*(-q.cubic-u)) := by
      linear_combination lin
    rw [←eqn,Int.mul_ediv_cancel_left _ nz,ite_eq_left ⟨rfl,prod⟩]
    exact List.mem_singleton_self _

def censusFactors (q : Coefficients) : List Factor :=
  .quart q :: (traceDomain q).flatMap fun u =>
    (if q.evalInt u = 0 then [.lin (-u),cubicComplement q u] else []) ++ quadraticFactorsAt q u

theorem mem_censusFactors {q : Coefficients} {F : Factor} :
    F ∈ censusFactors q ↔ F ∈ signedFactorCandidates q := by
  simp only [censusFactors,signedFactorCandidates,List.mem_cons,List.mem_flatMap,List.mem_append,
    mem_quadraticFactorsAt]

def censusCodegrees (q : Coefficients) : Bool :=
  let fs := censusFactors q
  fs.all fun f => f.dNumber || fs.any fun g => fs.any fun h =>
    decide (g.degree+h.degree=f.degree) &&
      [0,1,2,3].all fun x => decide (f.evalInt x=g.evalInt x*h.evalInt x)

theorem censusCodegrees_eq (q : Coefficients) : censusCodegrees q = ordinaryCodegreeSieve q := by
  apply Bool.eq_iff_iff.mpr
  simp only [censusCodegrees,ordinaryCodegreeSieve,List.all_eq_true,Bool.or_eq_true,
    List.any_eq_true,mem_censusFactors]

end Papers.Rank4
