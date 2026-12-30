/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:02:01 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.LinearEquivalence
public import CatLib.FusionCategory.Grothendieck.MarkedCoefficients
public import CatLib.FusionCategory.Deformation.TensoratorIdeal
public import CatLib.TensorCategory.CategorificationClasses

/-! # Tensor equivalence with prescribed labels by polynomial equations

A labelling first gives a linear equivalence. Only its tensorator and
a two-sided inverse are unknown. A pair of integral markings automatically
identifies the two units, even without a particular name for that label.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory DavydovYetter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

namespace SimpleClass
variable (k) (e : SimpleClass C ≃ SimpleClass D)

/-- Choose a linear equivalence by its effect on simple labels. -/
def linearModel := (exists_linearEquivalence k e).choose

instance : (linearModel k e).functor.Linear k :=
  (exists_linearEquivalence k e).choose_spec.1

theorem linearModel_labels : equivOfEquivalence (linearModel k e) = e :=
  (exists_linearEquivalence k e).choose_spec.2

omit [IsAlgClosed k] in
theorem unit_image (E : C ≌ D) (a : equivOfEquivalence E = e)
    (hu : e (fusionUnitClass k) = fusionUnitClass k) :
    Nonempty (𝟙_ D ≅ E.functor.obj (𝟙_ C)) :=
  ⟨(fusionUnitClassRepIso (C := D) k).symm ≪≫
    eqToIso (congrArg rep ((Equiv.ext_iff.mp a (fusionUnitClass k)).trans hu).symm) ≪≫
    mapRepIso E.functor _ ≪≫ E.functor.mapIso (fusionUnitClassRepIso k)⟩

/-- The inverse and associativity equations on the chosen linear model. -/
def tensorLiftIdeal :=
  let F := (linearModel k e).functor
  letI := F.additive_of_preserves_binary_products
  letI := finite_twoCochain k F
  letI := finite_inverseTwoCochain k F
  monoidalTensoratorIdeal k F

theorem tensorLift_iff_proper (hu : e (fusionUnitClass k) = fusionUnitClass k) :
    (∃ E : C ≌ D, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      equivOfEquivalence E = e) ↔ tensorLiftIdeal k e ≠ ⊤ := by
  let A := linearModel k e
  let := A.functor.additive_of_preserves_binary_products
  let := finite_twoCochain k A.functor
  let := finite_inverseTwoCochain k A.functor
  have a : equivOfEquivalence A = e := linearModel_labels k e
  refine Iff.trans ?_ (exists_monoidal_iff_proper k A.functor (unit_image k e A a hu))
  constructor
  · rintro ⟨E,lin,⟨mon⟩,lab⟩
    let i := isoOfLabels (split_of_isAlgClosed C k) (IsMultifusionCategory.semisimple (k := k))
      E A (lab.trans a.symm)
    exact ⟨Functor.Monoidal.transport i⟩
  · exact fun b => ⟨A, inferInstance, b, a⟩

end SimpleClass

namespace Categorification
variable {I R : Type*} [Ring R] {B : BasedRingData I R}
    (P : Categorification B k C) (Q : Categorification B k D)

/-- Match two based-ring markings label by label. -/
def labelMatching : SimpleClass C ≃ SimpleClass D := P.indices.symm.trans Q.indices

omit [IsAlgClosed k] in
@[simp] theorem labelMatching_apply (i : I) : P.labelMatching Q (P.indices i) = Q.indices i :=
  congrArg Q.indices (P.indices.symm_apply_apply i)

omit [IsAlgClosed k] in
theorem labelMatching_unit : P.labelMatching Q (fusionUnitClass k) = fusionUnitClass k :=
  Q.indices_unitClass P.basis_unitClass

/-- This works for any based ring marking, including a noncommutative ring. -/
theorem basedEquivalent_iff_proper :
    P.BasedEquivalent Q ↔ SimpleClass.tensorLiftIdeal k (P.labelMatching Q) ≠ ⊤ := by
  rw [← SimpleClass.tensorLift_iff_proper k _ (P.labelMatching_unit Q)]
  refine exists_congr fun E => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    ext a
    obtain ⟨i, rfl⟩ := P.indices.surjective a
    rw [labelMatching_apply]
    exact SimpleClass.eq_of_iso (SimpleClass.mapRepIso E.functor _ ≪≫ (h i).some)
  · intro h i
    exact ⟨(SimpleClass.mapRepIso E.functor _).symm ≪≫
      eqToIso (congrArg SimpleClass.rep ((Equiv.ext_iff.mp h _).trans (P.labelMatching_apply Q i)))⟩

end Categorification
end CatLib
