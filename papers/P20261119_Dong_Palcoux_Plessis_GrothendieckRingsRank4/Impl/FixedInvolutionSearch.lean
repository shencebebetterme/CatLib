/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CensusEntry
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmetic
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryCodegreeSieve
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmetic
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinarySearch

/-! # The fixed-involution census below 3600 -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization CatLib.FusionCenter
attribute [local instance] centerRigid

/-- The tensor parameters with the invertible simple in column one. -/
def fixedParameters (a b c d : ℕ) : Parameters := ⟨0,0,0,1,0,1,a,b,c,d⟩

/-- With both mixed coefficients nonzero, associativity determines the
fourth parameter from the first three. The tests only apply below 3600. -/
def fixedInteriorCheck (a b c : ℕ) : Bool :=
  let d := (b^2+c^2-(2+a*c))/b
  if b=0 ∨ c=0 ∨ d≥60 ∨ 2+a*c+b*d≠b^2+c^2 then true else
  let P := fixedParameters a b c d
  !(belowCutoff P 3600) || !(ordinaryCodegreeSieve (coefficients P.casimir)) ||
    !(sphericalArithmeticTest P) || decide (a=0 ∧ b=1 ∧ c=1 ∧ d=0)

/-- Associativity and the two arithmetic filters exclude every fixed
interior table other than the dihedral representation ring. -/
theorem fixed_interior_computation :
    (List.range 60).all (fun a => (List.range 60).all (fun b => (List.range 60).all
      (fun c => fixedInteriorCheck a b c)))=true := by
  native_decide

end Papers.Rank4
