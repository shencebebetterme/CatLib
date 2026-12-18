/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:25:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquareTwistCharacters
public import CatLib.FusionCategory.Frobenius.PairLink

/-! # Exchanging ordinary and character-weighted second moments

On any block of the restriction matrix away from the unit, the
normalized character evaluated on the ordinary indicator vector
belongs to the integer span of the pivotal dimensions in that block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "Z" => twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

theorem second_character_int (χ : GrothendieckRing C →+* ℂ) (i : I) :
    ∃ k : ℤ, (k : ℂ) = ∑ j : J,
      conj (χ (GrothendieckRing.of j.rep.1) / dualCodegree χ * (R i j : ℂ)) * Z j ^ 2 := by
  obtain ⟨b,_,sq,tr⟩ := character_moment p hs i χ 1
  let T := (generalizedRotationUnit p (ribbonCenterOfSpherical ℂ p hs)
    (centerBraidingTwist_induced p) b i.rep 1).val
  have invol : Function.Involutive T := by
    intro v
    change (T*T) v = v
    rw [← pow_two,show T ^ 2 = 1 from sq,Module.End.one_apply]
  obtain ⟨k,hk⟩ := BraidedFusionTrace.trace_int_of_involutive ℂ T invol
  exact ⟨k,hk.trans tr⟩

include hs in
/-- The integer coefficients are chosen once for all blocks. -/
theorem second_exchange (χ : GrothendieckRing C →+* ℂ) :
    ∃ k : I → ℤ, ∀ S : Finset I, fusionUnitClass ℂ ∉ S →
      (∀ j : J, ∀ i ∈ S, R i j ≠ 0 → ∀ a, R a j ≠ 0 → a ∈ S) →
      (∑ i ∈ S, pivotalDimension ℂ p i.rep * (k i : ℂ)) =
        D * ∑ i ∈ S, conj (χ (GrothendieckRing.of i.rep) / dualCodegree χ) *
          secondIndicator p i.rep := by
  choose k hk using second_character_int p hs χ
  refine ⟨k,fun S unit closed => ?_⟩
  let F (i : I) := conj (χ (GrothendieckRing.of i.rep) / dualCodegree χ)
  let d (i : I) := pivotalDimension ℂ p i.rep
  have rhs : D * ∑ i ∈ S, F i * secondIndicator p i.rep =
      ∑ i ∈ S, F i * ∑ j : J, ((R i j : ℂ) * pivotalDimension ℂ p j.rep.1) * Z j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ne : i ≠ fusionUnitClass ℂ := fun e => unit (e ▸ hi)
    rw [mul_left_comm,(induction_moments p hs i ne).second]
  rw [rhs]
  simp_rw [hk,mul_sum]
  rw [sum_comm,sum_comm (s := S)]
  refine sum_congr rfl fun j _ => ?_
  have reduce (v : I → ℂ) (hit : ∃ i ∈ S, R i j ≠ 0) :
      ∑ i, (R i j : ℂ) * v i = ∑ i ∈ S, (R i j : ℂ) * v i := by
    obtain ⟨a,ha,h⟩ := hit
    refine (sum_subset (subset_univ S) ?_).symm
    intro i _ off
    simp [show R i j = 0 from Classical.byContradiction fun t => off (closed j a ha h i t)]
  by_cases hit : ∃ i ∈ S, R i j ≠ 0
  · have val : pivotalDimension ℂ p j.rep.1 = ∑ i ∈ S, (R i j : ℂ) * d i := by
      rw [pivotalDimension_sum_simples]
      exact reduce d hit
    have ch : conj (χ (GrothendieckRing.of j.rep.1) / dualCodegree χ) =
        ∑ i ∈ S, (R i j : ℂ) * F i := by
      rw [GrothendieckRing.of_eq_sum_simples ℂ,map_sum,sum_div,map_sum,← reduce F hit]
      refine sum_congr rfl fun i _ => ?_
      simp [F,zsmul_eq_mul,mul_div_assoc]
      exact .inl rfl
    simp only [map_mul (starRingEnd ℂ) (_ / _) _,ch,map_natCast,val]
    calc
      _ = (∑ i ∈ S, (R i j : ℂ) * d i) * (∑ i ∈ S, (R i j : ℂ) * F i) * Z j ^ 2 := by
        rw [sum_mul,sum_mul]
        exact sum_congr rfl fun i _ => by unfold d; ring
      _ = _ := by
        rw [mul_comm (∑ i ∈ S, (R i j : ℂ) * d i),sum_mul,sum_mul]
        exact sum_congr rfl fun i _ => by ring
  push Not at hit
  exact sum_congr rfl fun i hi => by simp [hit i hi]

end CatLib.Frobenius.Tower
