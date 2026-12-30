/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:28:50 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.VacuumTrace
public import CatLib.FusionCategory.FusionMultiplicity.LabelTransport
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion
public import CatLib.FusionCategory.GoodReduction.VacuumNorm
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.NearIntegral.Spherical

/-! # Near-integrality and pivotal dimensions of near-group recouplings -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M}

/-- Multiplicity of three labelled lines, computed on arbitrary chosen representatives. -/
theorem Rules.Recoupling.lineClasses_multiplicity {k : Type} [Field k]
    (R : N.Recoupling k) (i j l : I) :
    fusionMultiplicity k (R.lineClasses i).rep (R.lineClasses j).rep (R.lineClasses l).rep =
      Fintype.card {m : M // N.allows i j l m} := by
  let e := Fintype.equivFin I
  have h := R.categoryTable_numbering e.symm (e i) (e j) (e l)
  simp only [categoryTable,Rules.Recoupling.numbering,Equiv.trans_apply,
    Equiv.symm_apply_apply] at h
  exact h

namespace NearGroup

variable (S : NearGroup N G) (R : N.Recoupling ℂ) [RigidCategory R.Space]

/-- Omitting the exceptional line leaves a tensor-closed set of simple classes. -/
theorem near_integral : let := FusionCategory.ofExisting ℂ R.Space
    IsNearIntegralAt ℂ (R.lineClasses S.star) := by
  let := FusionCategory.ofExisting ℂ R.Space
  refine ⟨ClosedSimpleClasses.ofTensorClosed ℂ (fun i => i ≠ R.lineClasses S.star)
    ?_ ?_, fun _ => Iff.rfl⟩
  · exact fun e => S.star_ne_unit (R.lineClasses.injective e.symm)
  rintro i j l hi hj nz rfl
  obtain ⟨a,rfl⟩ := R.lineClasses.surjective i
  obtain ⟨b,rfl⟩ := R.lineClasses.surjective j
  rcases S.cover a with rfl|⟨g,rfl⟩
  · exact hi rfl
  rcases S.cover b with rfl|⟨h,rfl⟩
  · exact hj rfl
  rw [R.lineClasses_multiplicity] at nz
  obtain ⟨m,hm⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero nz)
  exact S.star_ne _ ((S.gg ..).mp hm).1

variable [Fintype G]

/-- The exceptional dimension satisfies the near-group equation for every pivot. -/
theorem pivotal_square (p : PivotalStructure R.Space) :
    let δ := pivotalDimension ℂ p (R.lineClasses S.star).rep
    δ ^ 2 = (Fintype.card M : ℂ) * δ + (Fintype.card G : ℂ) := by
  let := FusionCategory.ofExisting ℂ R.Space
  let := Fintype.ofEquiv I R.lineClasses
  let v (i : I) := pivotalDimension ℂ p (R.lineClasses i).rep
  have mul (i j : I) :
      v i * v j = ∑ l, (Fintype.card {m : M // N.allows i j l m} : ℂ) * v l := by
    dsimp only [v]
    rw [← pivotalCharacter_of,← pivotalCharacter_of,← map_mul,
      ← GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ,map_sum,
      ← R.lineClasses.sum_comp]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_zsmul,zsmul_eq_mul,Int.cast_natCast,pivotalCharacter_of,
      ← R.lineClasses_multiplicity]
    rfl
  have nz : v S.star ≠ 0 := simple_quantumDimension_ne_zero
    (X := (R.lineClasses S.star).rep) ℂ (p.iso.app _)
  have lin (g : G) : v (S.line g) = 1 := by
    apply mul_right_cancel₀ nz
    rw [one_mul,mul,Finset.sum_eq_single S.star]
    · simp [S.gx]
    · intro x _ ne
      simp [S.gx,ne]
    · simp
  change v S.star ^ 2 = _ * v S.star + _
  rw [pow_two,mul,S.sum_labels]
  simp [S.xxg,S.xxx,lin,Fintype.card_subtype]

end NearGroup
end CatLib.FusionMultiplicity
