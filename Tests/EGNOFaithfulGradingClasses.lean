/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:46:14 +08:00
-/
import CatLib.FusionRing.Grading.FaithfulClasses

/-! EGNO 4.14.8. These tests have no finiteness assumption on the basis or groups. -/

open CatLib

universe u v w z
variable {ι : Type u} {A : Type v} [Ring A] (B : BasedRingData ι A) (hu : B.IsUnital)
    {G : Type w} {K : Type z} [Group G] [Group K]

example (d : B.Grading G) (e : B.Grading K) (hd : d.IsFaithful B.toPositiveBasis)
    (he : e.IsFaithful B.toPositiveBasis) :
    (∃ φ : G ≃* K, ∀ i, φ (d.degree i) = e.degree i) ↔
      (d.lift B.toPositiveBasis).ker = (e.lift B.toPositiveBasis).ker :=
  d.equivalent_iff_ker_eq B.toPositiveBasis e hd he

example (d : B.Grading G) (hd : d.IsFaithful B.toPositiveBasis) :
    ∃ e : B.FaithfulGrading, ∃ φ : G ≃* e.G, ∀ i, φ (d.degree i) = e.grading.degree i :=
  ⟨_, B.equivalent_quotientGrading hu d hd⟩

example : B.FaithfulGradingClasses ≃ {H : Subgroup B.UniversalGradingGroup // H.Normal} :=
  B.faithfulGradingClassesEquiv hu

example (d : B.FaithfulGrading) (i : ι) :
    B.universalGrading.degree i ∈ (B.faithfulGradingClassesEquiv hu (B.gradingClass d)).val ↔
      d.grading.degree i = 1 :=
  B.mem_faithfulGradingClassesEquiv hu d i

variable (H : {H : Subgroup B.UniversalGradingGroup // H.Normal})

example : (B.faithfulGradingClassesEquiv hu).symm H = B.gradingClass (B.quotientGrading hu H) :=
  B.faithfulGradingClassesEquiv_symm_apply hu H

example (i : ι) :
    (B.quotientGrading hu H).grading.degree i = 1 ↔ B.universalGrading.degree i ∈ H.val :=
  B.quotientGrading_degree_eq_one_iff hu H i

example (d : B.Grading G) (h : ∀ i, B.universalGrading.degree i ∈ H.val → d.degree i = 1) :
    ∃! f : (B.quotientGrading hu H).G →* G,
      ∀ i, f ((B.quotientGrading hu H).grading.degree i) = d.degree i :=
  B.quotientGrading_universal hu H d h

#print axioms PositiveBasis.Grading.equivalent_iff_ker_eq
#print axioms BasedRingData.equivalent_quotientGrading
#print axioms BasedRingData.gradingClass_eq_iff
#print axioms BasedRingData.quotientGrading_universal
#print axioms BasedRingData.faithfulGradingClassesEquiv
#print axioms BasedRingData.mem_faithfulGradingClassesEquiv
#print axioms BasedRingData.quotientGrading_degree_eq_one_iff
#print axioms BasedRingData.faithfulGradingClassesEquiv_symm_apply
