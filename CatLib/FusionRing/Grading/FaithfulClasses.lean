/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:44:50 +08:00
-/
module

public import CatLib.FusionRing.Grading.UniversalGrading
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Faithful gradings and normal subgroups (EGNO 4.14.8)

Two faithful gradings are equivalent if a group isomorphism identifies their
degree maps. Their kernels in the universal grading group classify them.
The criterion allows grading groups in unrelated universes. To form a single
quotient of all gradings we use groups in the universe of the basis labels.
Every faithful grading has such a representative, by the first isomorphism theorem.

The ring argument works in arbitrary rank. Its application to categories uses
the semisimplicity assumption in the erratum to the beginning of §4.14.
-/

@[expose] public section
namespace CatLib

universe u v
variable {ι : Type u} {A : Type v} [Ring A]

namespace PositiveBasis.Grading

variable (B : PositiveBasis ι A) {G H : Type*} [Group G] [Group H]
    (d : B.Grading G) (e : B.Grading H)

/-- A change of grading group preserving the degree of each basis element. -/
def Equivalent : Prop :=
  ∃ φ : G ≃* H, ∀ i, φ (d.degree i) = e.degree i

/-- A faithful grading identifies its target with the quotient by its universal kernel. -/
noncomputable def quotientKerEquiv (hd : d.IsFaithful B) :
    B.UniversalGradingGroup ⧸ (d.lift B).ker ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective _ (d.lift_surjective B hd)

/-- On the canonical degree of a label the quotient isomorphism recovers its given degree. -/
@[simp] theorem quotientKerEquiv_degree (hd : d.IsFaithful B) (i : ι) :
    d.quotientKerEquiv B hd (QuotientGroup.mk (B.universalGrading.degree i)) = d.degree i :=
  d.lift_degree B i

/-- The second grading factors through a faithful first grading exactly
when the corresponding universal kernels are nested. The second grading
can have smaller support than its grading group. -/
theorem factor_iff_ker_le (hd : d.IsFaithful B) :
    (∃! φ : G →* H, ∀ i, φ (d.degree i) = e.degree i) ↔
      (d.lift B).ker ≤ (e.lift B).ker := by
  constructor
  · rintro ⟨φ,hφ,_⟩
    rw [← e.lift_unique B (φ.comp (d.lift B)) (fun i => by simp [hφ])]
    intro x hx
    exact MonoidHom.mem_ker.mpr
      ((congrArg φ (MonoidHom.mem_ker.mp hx)).trans (map_one φ))
  · intro h
    let φ := (d.lift B).liftOfSurjective (d.lift_surjective B hd) ⟨e.lift B,h⟩
    have comp : φ.comp (d.lift B) = e.lift B :=
      MonoidHom.liftOfRightInverse_comp _ _ _ _
    have step (i : ι) : φ (d.degree i) = e.degree i := by
      rw [← d.lift_degree B, ← MonoidHom.comp_apply, comp, e.lift_degree]
    refine ⟨φ,step,fun f hf => MonoidHom.ext fun g => ?_⟩
    obtain ⟨i,rfl⟩ := hd g
    exact (hf i).trans (step i).symm

/-- If the universal grading is faithful, containment of kernels
is detected on individual basis elements of degree one. -/
theorem lift_ker_le_iff (hu : B.universalGrading.IsFaithful B) :
    (d.lift B).ker ≤ (e.lift B).ker ↔ ∀ i, d.degree i = 1 → e.degree i = 1 := by
  constructor
  · intro h i hi
    rw [← e.lift_degree B, ← MonoidHom.mem_ker]
    exact h (MonoidHom.mem_ker.mpr ((d.lift_degree B i).trans hi))
  · intro h x
    obtain ⟨i,rfl⟩ := hu x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, d.lift_degree, e.lift_degree]
    exact h i

/-- The kernel test for equivalence, with no size constraint on either group. -/
theorem equivalent_iff_ker_eq (hd : d.IsFaithful B) (he : e.IsFaithful B) :
    d.Equivalent B e ↔ (d.lift B).ker = (e.lift B).ker := by
  constructor
  · rintro ⟨φ, hφ⟩
    have comp : φ.toMonoidHom.comp (d.lift B) = e.lift B :=
      e.lift_unique B _ (fun i => by simp [hφ])
    ext g
    rw [← comp, MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact (map_eq_one_iff φ φ.injective).symm
  · intro h
    refine ⟨((d.quotientKerEquiv B hd).symm.trans
      (QuotientGroup.quotientMulEquivOfEq h)).trans (e.quotientKerEquiv B he), fun i => ?_⟩
    have hdeg := (d.quotientKerEquiv B hd).symm_apply_eq.mpr
      (d.quotientKerEquiv_degree B hd i).symm
    simp only [MulEquiv.trans_apply, hdeg, QuotientGroup.quotientMulEquivOfEq_mk,
      quotientKerEquiv_degree]

end PositiveBasis.Grading

namespace BasedRingData

variable (B : BasedRingData ι A)

/-- A faithful grading, including the grading group as part of the data. -/
structure FaithfulGrading where
  /-- The grading group has a representative in the universe of labels. -/
  G : Type u
  /-- Multiplication of degrees. -/
  [group : Group G]
  /-- The assignment of a degree to each label. -/
  grading : B.Grading G
  /-- Every element of the group occurs as a degree. -/
  faithful : grading.IsFaithful B.toPositiveBasis

attribute [instance] FaithfulGrading.group

/-- The kernel is normal in the universal group. -/
def gradingKernel (d : B.FaithfulGrading) :
    {H : Subgroup B.UniversalGradingGroup // H.Normal} :=
  ⟨(d.grading.lift B.toPositiveBasis).ker, inferInstance⟩

/-- The equivalence relation on faithful gradings is change of grading group. -/
def faithfulGradingSetoid : Setoid B.FaithfulGrading where
  r d e := d.grading.Equivalent B.toPositiveBasis e.grading
  iseqv := by
    constructor
    · exact fun d => ⟨MulEquiv.refl _, fun _ => rfl⟩
    · rintro _ _ ⟨φ, h⟩
      exact ⟨φ.symm, fun i => φ.symm_apply_eq.mpr (h i).symm⟩
    · rintro _ _ _ ⟨φ, h⟩ ⟨ψ, l⟩
      exact ⟨φ.trans ψ, fun i => (congrArg ψ (h i)).trans (l i)⟩

/-- Faithful gradings up to degree-preserving group isomorphism. -/
abbrev FaithfulGradingClasses := Quotient B.faithfulGradingSetoid

/-- The equivalence class represented by a grading. -/
def gradingClass (d : B.FaithfulGrading) : B.FaithfulGradingClasses :=
  Quotient.mk B.faithfulGradingSetoid d

theorem gradingClass_eq_iff (d e : B.FaithfulGrading) :
    B.gradingClass d = B.gradingClass e ↔ ∃ φ : d.G ≃* e.G, ∀ i,
      φ (d.grading.degree i) = e.grading.degree i :=
  Quotient.eq

theorem gradingClass_eq_iff_ker_eq (d e : B.FaithfulGrading) :
    B.gradingClass d = B.gradingClass e ↔ B.gradingKernel d = B.gradingKernel e := by
  rw [B.gradingClass_eq_iff, Subtype.ext_iff]
  exact d.grading.equivalent_iff_ker_eq B.toPositiveBasis e.grading d.faithful e.faithful

variable (hu : B.IsUnital)

/-- The quotient grading by a normal subgroup of the universal grading group.
Faithfulness follows from that of the universal grading. -/
def quotientGrading (H : {H : Subgroup B.UniversalGradingGroup // H.Normal}) :
    B.FaithfulGrading := by
  letI := H.property
  exact
    { G := B.UniversalGradingGroup ⧸ H.val
      grading :=
        { degree := (QuotientGroup.mk' H.val) ∘ B.universalGrading.degree
          mul_degree := fun i j l hl => by
            simp only [Function.comp_apply, B.universalGrading.mul_degree i j l hl, map_mul] }
      faithful := (QuotientGroup.mk'_surjective H.val).comp (B.universalGrading_faithful hu) }

/-- The new trivial component consists of the labels with universal degree in `H`. -/
@[simp] theorem quotientGrading_degree_eq_one_iff
    (H : {H : Subgroup B.UniversalGradingGroup // H.Normal}) (i : ι) :
    (B.quotientGrading hu H).grading.degree i = 1 ↔ B.universalGrading.degree i ∈ H.val := by
  let := H.property
  exact QuotientGroup.eq_one_iff _

/-- Universality among gradings trivial on the prescribed labels. The target
grading need not be faithful. -/
theorem quotientGrading_universal (H : {H : Subgroup B.UniversalGradingGroup // H.Normal})
    {G : Type*} [Group G] (d : B.Grading G)
    (trivial : ∀ i, B.universalGrading.degree i ∈ H.val → d.degree i = 1) :
    ∃! f : (B.quotientGrading hu H).G →* G, ∀ i,
      f ((B.quotientGrading hu H).grading.degree i) = d.degree i := by
  let q := B.quotientGrading hu H
  apply (q.grading.factor_iff_ker_le B.toPositiveBasis d q.faithful).mpr
  apply (q.grading.lift_ker_le_iff B.toPositiveBasis d (B.universalGrading_faithful hu)).mpr
  exact fun i hi => trivial i ((B.quotientGrading_degree_eq_one_iff hu H i).mp hi)

/-- The lift of the quotient grading is the canonical quotient map. -/
@[simp] theorem gradingKernel_quotientGrading
    (H : {H : Subgroup B.UniversalGradingGroup // H.Normal}) :
    B.gradingKernel (B.quotientGrading hu H) = H := by
  let := H.property
  apply Subtype.ext
  have lift := (B.quotientGrading hu H).grading.lift_unique B.toPositiveBasis
    (QuotientGroup.mk' H.val) (fun _ => rfl)
  exact (congrArg MonoidHom.ker lift.symm).trans (QuotientGroup.ker_mk' H.val)

/-- Even for a target group in a larger universe, every faithful grading
is equivalent to a quotient grading in the universe of the labels. -/
theorem equivalent_quotientGrading {G : Type*} [Group G] (d : B.Grading G)
    (hd : d.IsFaithful B.toPositiveBasis) :
    d.Equivalent B.toPositiveBasis
      (B.quotientGrading hu ⟨(d.lift B.toPositiveBasis).ker, inferInstance⟩).grading := by
  refine ⟨(d.quotientKerEquiv B.toPositiveBasis hd).symm, fun i => ?_⟩
  exact (d.quotientKerEquiv B.toPositiveBasis hd).symm_apply_eq.mpr
    (d.quotientKerEquiv_degree B.toPositiveBasis hd i).symm

/-- EGNO 4.14.8, first bijection. A class goes to its kernel and a normal
subgroup goes to the class of the quotient grading. -/
def faithfulGradingClassesEquiv :
    B.FaithfulGradingClasses ≃ {H : Subgroup B.UniversalGradingGroup // H.Normal} where
  toFun := Quotient.lift B.gradingKernel fun d e h =>
    (B.gradingClass_eq_iff_ker_eq d e).mp (Quotient.sound h)
  invFun H := B.gradingClass (B.quotientGrading hu H)
  left_inv := by
    refine Quotient.ind ?_
    intro d
    exact (B.gradingClass_eq_iff_ker_eq _ d).mpr (B.gradingKernel_quotientGrading hu _)
  right_inv := B.gradingKernel_quotientGrading hu

/-- Compute the normal subgroup on a representative. -/
@[simp] theorem faithfulGradingClassesEquiv_apply (d : B.FaithfulGrading) :
    B.faithfulGradingClassesEquiv hu (B.gradingClass d) = B.gradingKernel d := rfl

/-- The inverse sends a normal subgroup to the quotient grading. -/
@[simp] theorem faithfulGradingClassesEquiv_symm_apply
    (H : {H : Subgroup B.UniversalGradingGroup // H.Normal}) :
    (B.faithfulGradingClassesEquiv hu).symm H = B.gradingClass (B.quotientGrading hu H) := rfl

/-- Pulling the kernel back to labels recovers the original trivial component. -/
theorem mem_faithfulGradingClassesEquiv (d : B.FaithfulGrading) (i : ι) :
    B.universalGrading.degree i ∈ (B.faithfulGradingClassesEquiv hu (B.gradingClass d)).val ↔
      d.grading.degree i = 1 := by
  change B.universalGrading.degree i ∈ (d.grading.lift B.toPositiveBasis).ker ↔ _
  rw [MonoidHom.mem_ker, PositiveBasis.Grading.lift_degree]

end BasedRingData
end CatLib
