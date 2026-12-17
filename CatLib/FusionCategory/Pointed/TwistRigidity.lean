/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:54:23 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.FixedParameters
public import CatLib.Models.GradedVec.Twist.Cohomology
public import CatLib.FusionCategory.Center.MoritaCriterion

/-! # An untwisted pointed category detects a nontrivial associator by Morita invariants

The class count of indecomposable module categories decreases strictly
for a nontrivial twist on the same group. This supplies the rigidity
step in Nikshych–Riepel, Remark 7.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory SubgroupDatum SemisimpleModuleModel
open scoped Classical
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  [IsAlgClosed k] [CharZero k] {h : IsAssociatorCocycle ω}

abbrev Untwisted (k G : Type u) [Field k] [Group G] :=
  TwistedGradedVec (fun _ _ _ : G => (1 : kˣ)) (trivialTwist k G)

local notation "T" => TwistedGradedVec ω h
local notation "V" => Untwisted k G

/-- No fixed-point term of the Burnside sum increases, and the identity
term loses at least the untwisted parameter on the whole group. -/
theorem module_count_lt_of_twist (nz : h.cohomologyClass ≠ 0) :
    Nat.card (Classes k T) < Nat.card (Classes k (Untwisted k G)) := by
  let := Fintype.ofFinite G
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Nat.card G))
  rw [count_modules h,count_modules (trivialTwist k G)]
  exact Finset.sum_lt_sum (fun x _ => fixed_le h x)
    ⟨1,Finset.mem_univ _,fixed_one_lt nz⟩

theorem morita_untwisted_iff :
    AreCategoricallyMoritaEquivalent.{u+1,u} k (T) (V) ↔ h.cohomologyClass = 0 := by
  constructor
  · intro m
    obtain ⟨Z⟩ := m.equivalentCenters.nonempty_linearBraidedEquivalence
    by_contra nz
    exact (module_count_lt_of_twist nz).ne (Nat.card_congr (ofCenterEquivalence Z))
  · intro e
    obtain ⟨F,⟨mon⟩,lin⟩ := equivalent_of_cohomologyClass_eq h (trivialTwist k G)
      (e.trans (cohomologyClass_one _).symm)
    exact (FusionCenter.braidedEquivalence (k := k) F).symm.moritaOfCenters

/-- For the same grading group, Morita equivalence to Vec_G forces tensor
equivalence, with no restriction on the finite group. -/
theorem equivalent_of_morita_untwisted
    (m : AreCategoricallyMoritaEquivalent.{u+1,u} k (T) (V)) :
    ∃ F : T ≌ V, Nonempty F.functor.Monoidal ∧ F.functor.Linear k :=
  equivalent_of_cohomologyClass_eq h (trivialTwist k G)
    ((morita_untwisted_iff.mp m).trans (cohomologyClass_one _).symm)

end CatLib.TwistedGradedVec
