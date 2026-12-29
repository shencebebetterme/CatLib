/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.FixedBound
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CensusEntry
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmetic
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.FixedCubic

/-! # The fixed-involution census below 3600 -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization CatLib.FusionCenter
attribute [local instance] centerRigid

export CatLib.RankFour.Census (fixedParameters)

/-- With both mixed coefficients nonzero, associativity determines the
fourth parameter from the first three. The tests only apply below 3600. -/
def fixedInteriorCheck (a b c : ℕ) : Bool :=
  let d := (b^2+c^2-(2+a*c))/b
  if b=0 ∨ c=0 ∨ d≥60 ∨ 2+a*c+b*d≠b^2+c^2 then true else
  let P := fixedParameters a b c d
  !(belowCutoff P 3600) || !(ordinaryCodegreeSieve (coefficients P.casimir)) ||
    !(sphericalArithmeticTest P) || decide (a=0 ∧ b=1 ∧ c=1 ∧ d=0)


private def trace (a b c d : ℤ) : ℤ := 14 + a^2 + 3*(b^2+c^2) + d^2

private def scale (a b c d : ℤ) : ℤ :=
  8 * trace a b c d - 36 + (a*d-b*c)^2 + 4*(a*c-b^2+1)^2

set_option maxHeartbeats 800000 in
private theorem fixed_quartic {a b c d : ℕ} (assoc : 2+a*c+b*d=b^2+c^2) :
    coefficients (fixedParameters a b c d).casimir =
      FixedCubic.quartic (trace a b c d) (scale a b c d) := by
  have eq : 2+(a:ℤ)*c+(b:ℤ)*d=(b:ℤ)^2+(c:ℤ)^2 := by exact_mod_cast assoc
  rw [← gramEntries_eq]
  simp [fixedParameters,gramEntries,Matrix.cons_val,FixedCubic.quartic,coefficients,minor2,
    minor3,det4,scale,trace]
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · linear_combination -2*((a:ℤ)*c-(b:ℤ)^2-(b:ℤ)*d+(c:ℤ)^2+4)*eq
  · linear_combination 4*((a:ℤ)*c-(b:ℤ)^2-3*(b:ℤ)*d+3*(c:ℤ)^2+12)*eq
  · linear_combination 16*((b:ℤ)*d-(c:ℤ)^2-4)*eq

private def certificate (a b c : ℕ) : Bool :=
  let d := (b^2+c^2-(2+a*c))/b
  if b=0 ∨ c=0 ∨ d≥60 ∨ 2+a*c+b*d≠b^2+c^2 then true else
  let S := trace a b c d
  let B := scale a b c d
  let q := FixedCubic.quartic S B
  !(FixedCubic.test S B) || !(belowCutoffEntries (fixedParameters a b c d) 3600) ||
    decide (a=0 ∧ b=1 ∧ c=1 ∧ d=0) ||
    (censusFactors q).all fun h => !(quarticNorm q h && passesSphericalMoments q h &&
      passesSphericalNorm q h)

set_option maxHeartbeats 650000 in
private theorem sound (a b c : ℕ) (ok : certificate a b c = true) :
    fixedInteriorCheck a b c = true := by
  let d := (b^2+c^2-(2+a*c))/b
  have short : 2 < trace a b c d := by
    unfold trace
    nlinarith only [sq_nonneg (a:ℤ),sq_nonneg (b:ℤ),sq_nonneg (c:ℤ),sq_nonneg (d:ℤ)]
  have pos : 0 < scale a b c d := by
    unfold scale
    nlinarith only [show 14 ≤ trace a b c d by
      unfold trace
      nlinarith only [sq_nonneg (a:ℤ),sq_nonneg (b:ℤ),sq_nonneg (c:ℤ),sq_nonneg (d:ℤ)],
      sq_nonneg ((a:ℤ)*d-(b:ℤ)*c),sq_nonneg ((a:ℤ)*c-(b:ℤ)^2+1)]
  unfold certificate at ok
  unfold fixedInteriorCheck
  dsimp only at ok ⊢
  split
  · rfl
  rename_i interior
  have assoc : 2+a*c+b*d=b^2+c^2 := not_not.mp (not_or.mp (not_or.mp (not_or.mp interior).2).2).2
  rw [ite_eq_right interior,belowCutoffEntries_eq] at ok
  rw [fixed_quartic assoc]
  by_contra bad
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at bad
  simp only [not_or] at bad
  obtain ⟨⟨⟨cut,sieve⟩,arith⟩,notD⟩ := bad
  have pass := FixedCubic.test_of_sieve short pos (Bool.eq_true_of_not_eq_false sieve)
  dsimp only [d] at pass
  have found := Bool.eq_true_of_not_eq_false arith
  unfold sphericalArithmeticTest at found
  dsimp only at found
  rw [fixed_quartic assoc] at found
  obtain ⟨h,member,hit⟩ := List.any_eq_true.mp found
  obtain ⟨norm,moment⟩ := Bool.and_eq_true_iff.mp hit
  simp only [pass,Bool.not_true,Bool.eq_true_of_not_eq_false cut,decide_eq_false notD,
    Bool.false_or] at ok
  have neg := List.all_eq_true.mp ok h (mem_censusFactors.mpr member)
  rw [quarticNorm_of_passes norm,moment,norm] at neg
  exact Bool.false_ne_true neg

private def slice (a : ℕ) : Bool :=
  (List.range 60).all fun b => (List.range 60).all fun c => certificate a b c

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
private theorem verified : (List.range 60).all slice = true := by
  have parts : List.range 60 = List.range' 0 10 ++ List.range' 10 10 ++
      List.range' 20 10 ++ List.range' 30 10 ++ List.range' 40 10 ++ List.range' 50 10 := by
    decide +kernel
  rw [parts]
  simp only [List.all_append,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- Associativity and the two arithmetic filters exclude every fixed
interior table other than the dihedral representation ring. -/
theorem fixed_interior_computation :
    (List.range 60).all (fun a => (List.range 60).all (fun b => (List.range 60).all
      (fun c => fixedInteriorCheck a b c)))=true := by
  simp only [List.all_eq_true]
  intro a ha b hb c hc
  apply sound
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp verified a ha) b hb) c hc

end Papers.Rank4
