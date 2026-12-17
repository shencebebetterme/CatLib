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
  let F := divisorKeys r
  let G := divisorKeys s
  G.any fun e => dominatesNorms e (F ++ G) && traceNormTest s e

def boundedNormCheck (n : Parameters) : Bool :=
  decide (n ∈ ordinaryFieldCandidates) ||
    (signedPolynomials n).all (fun q => !(strengthenedNormTest (coefficients n.casimir) q))

/-- The additional norm condition removes every strict signed lift outside
the 41 rows already checked in Proposition 12.2. -/
theorem bounded_norm_census : (ordinaryCensus 31 1000).all boundedNormCheck = true := by
  native_decide

end Papers.Rank4
