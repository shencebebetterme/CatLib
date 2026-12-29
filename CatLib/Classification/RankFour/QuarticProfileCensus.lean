/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:17:40 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticProfiles.TraceSmall
public import CatLib.Classification.RankFour.QuarticProfiles.TraceEleven
public import CatLib.Classification.RankFour.QuarticProfiles.TraceTwelve
public import CatLib.Classification.RankFour.QuarticProfiles.TraceThirteen

/-! # The six possible weighted moments of a quartic dimension ratio

We assemble the independent checks for traces five through thirteen, and
compute the exact rational second moments needed for the final obstruction.
See §3.5 of Dong–Palcoux–Plessis, *Grothendieck rings of complex fusion
categories: rank 4* (v2).
-/

@[expose] public section
namespace CatLib.RankFour.QuarticProfiles

private theorem combine {L M : List RatioPolynomial} {a b c d : ℕ} {R S : List Profile}
    (left : census L=(a,b,R)) (right : census M=(c,d,S)) :
    census (L++M)=(a+c,b+d,R++S) :=
  census_append L M a b c d R S left right

private theorem result : census polynomials=(131,433,six) := by
  have tr : ((positiveRange 13).filter fun t => decide (5≤t)) = [5,6,7,8,9,10,11,12,13] := by decide
  rw [polynomials,tr]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact combine trace5 (combine trace6 (combine trace7 (combine trace8 (combine trace9
    (combine trace10 (combine trace11 (combine trace12 trace13)))))))

/-- Exact counts before and after the index and norm divisibility tests. -/
theorem census_counts : polynomials.length=131 ∧ (polynomials.flatMap momentPairs).length=433 :=
  ⟨congrArg Prod.fst result,congrArg (fun x => x.2.1) result⟩

/-- All surviving profiles, in trace and coefficient order. -/
theorem census_six : survivingProfiles=six := congrArg (fun x => x.2.2) result

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
/-- All six exact rational traces exceed the Fourier bound of five eighths. -/
theorem six_traces :
    six.map (fun r => traceSq r.P r.m₂ r.m₃)=[11/17,197/258,69/109,171/208,19/30,17/24] ∧
    six.all (fun r => decide (69/109≤traceSq r.P r.m₂ r.m₃))=true := by decide +kernel

end CatLib.RankFour.QuarticProfiles
