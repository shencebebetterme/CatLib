/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryResult
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryResult

/-! # A second norm check on the full bounded census

For the minimal polynomial of the signed global dimension, its constant
term divides its trace raised to its degree. The trace is positive and at
most the trace of the signed Casimir, with equality in degree four.
Checking this necessary condition on all 1,642 ordinary tensors avoids
assuming the ordinary field or invertibility filters in the descent.
-/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

def traceNormTest (s : Coefficients) (e : NormKey) : Bool :=
  if e.1 = 4 then decide (e.2 ∣ (-s.cubic).natAbs ^ e.1)
  else (traceDomain s).any (fun u => decide (0 < u ∧ e.2 ∣ u.natAbs ^ e.1))

def strengthenedNormTest (r s : Coefficients) : Bool :=
  normTestWith r s (traceNormTest s)

def boundedNormCheck (n : Parameters) : Bool :=
  decide (n ∈ ordinaryFieldCandidates) ||
    (signedPolynomials n).all (fun q => !(strengthenedNormTest (coefficients n.casimir) q))

/-- If a signed lift survives, the trace of its distinguished irreducible
factor witnesses the ordinary norm dividing a fourth power. -/
private def possibleTrace (r : Coefficients) : Bool :=
  (List.range (-r.cubic).toNat).any fun k => decide (r.constant.natAbs ∣ (k+1)^4)

/-- Filter with the ordinary norm before enumerating signed lifts. After
that first filter it suffices to check every lift without deduplication. -/
private def checkRow (n : Parameters) : Bool :=
  let r := coefficients (gramEntries n)
  decide (n ∈ ordinaryFieldCandidates) || !(possibleTrace r) ||
    (strictSignedTables n).all (fun p => !(strengthenedNormTest r (coefficients (gramEntries p))))

private theorem trace_bounds {p n : Parameters} (hp : p ∈ strictSignedTables n) :
    0 < -(coefficients p.casimir).cubic ∧
      -(coefficients p.casimir).cubic ≤ -(coefficients n.casimir).cubic := by
  have h := ((mem_search ..).mp (List.mem_filter.mp hp).1).1
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := h
  have sq {x y : ℤ} (mem : x ∈ signedEntries y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (mem_signedEntries.mp mem).1 2
  rw [←gramEntries_eq,←gramEntries_eq]
  simp only [coefficients,gramEntries,Matrix.cons_val,neg_neg]
  constructor
  · linarith only [sq_nonneg p.a,sq_nonneg p.b,sq_nonneg p.c,sq_nonneg p.d,sq_nonneg p.e,
      sq_nonneg p.f,sq_nonneg p.g,sq_nonneg p.h,sq_nonneg p.i,sq_nonneg p.j]
  · linarith only [sq (List.mem_filter.mp a).1,sq (List.mem_filter.mp b).1,
      sq (List.mem_filter.mp c).1,sq d,sq e,sq f,sq g,sq h,sq i,sq j]

private theorem possibleTrace_of_test {p n : Parameters} (hp : p ∈ strictSignedTables n)
    (test : strengthenedNormTest (coefficients n.casimir) (coefficients p.casimir) = true) :
    possibleTrace (coefficients n.casimir) = true := by
  let r := coefficients n.casimir
  let s := coefficients p.casimir
  obtain ⟨lo,hi⟩ : 0 < -s.cubic ∧ -s.cubic ≤ -r.cubic := trace_bounds hp
  obtain ⟨e,he,norm,tr⟩ := (normTestWith_iff r s (traceNormTest s)).mp test
  obtain ⟨u,hpos,hbound,hdvd⟩ : ∃ u : ℤ, 0 < u ∧ u ≤ -s.cubic ∧ e.2 ∣ u.natAbs ^ e.1 := by
    unfold traceNormTest at tr
    split at tr
    · exact ⟨_,lo,le_rfl,of_decide_eq_true tr⟩
    · obtain ⟨u,mem,ok⟩ := List.any_eq_true.mp tr
      obtain ⟨pos,dvd⟩ := of_decide_eq_true ok
      refine ⟨u,pos,?_,dvd⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
      have := List.mem_range.mp hk
      change (k:ℤ) ≤ -s.cubic
      omega
  have div : r.constant.natAbs ^ e.1 ∣ e.2 ^ 4 :=
    norm (4,r.constant.natAbs) (List.mem_append_left _ (List.mem_cons_self ..))
  apply List.any_eq_true.mpr
  refine ⟨u.natAbs-1,List.mem_range.mpr (by change _ < (-r.cubic).toNat; omega),decide_eq_true ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u.natAbs)]
  apply (Nat.pow_dvd_pow_iff (normKey_data he).1.ne').mp
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  exact div.trans (pow_dvd_pow_of_dvd hdvd _)

private theorem checkRow_sound (n : Parameters) (ok : checkRow n = true) :
    boundedNormCheck n = true := by
  simp only [checkRow,gramEntries_eq,Bool.or_eq_true,List.all_eq_true] at ok
  apply Bool.or_eq_true_iff.mpr
  by_cases mem : n ∈ ordinaryFieldCandidates
  · exact Or.inl (decide_eq_true mem)
  right
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hq)
  rcases ok with (hm|no)|all
  · exact (mem (of_decide_eq_true hm)).elim
  · simp only [Bool.not_eq_true'] at no ⊢
    exact Bool.eq_false_iff.mpr fun test => by
      rw [possibleTrace_of_test hp test] at no
      cases no
  · exact all _ hp

/-- The additional norm condition removes every strict signed lift outside
the 41 rows already checked in Proposition 12.2. -/
theorem bounded_norm_census : (ordinaryCensus 31 1000).all boundedNormCheck = true := by
  suffices ok : (ordinaryCensus 31 1000).all checkRow = true from
    List.all_eq_true.mpr fun n hn => checkRow_sound n (List.all_eq_true.mp ok n hn)
  native_decide

end Papers.Rank4
