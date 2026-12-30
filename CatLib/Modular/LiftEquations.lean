/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:50:49 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedLabelEquations
public import CatLib.Modular.DataLift

/-! # Lifting a prescribed modular-data equivalence by equations

Choose a linear equivalence inducing the given bijection on simple classes.
No compatibility with tensor products is built into that choice. A lift exists
exactly when the polynomial ideal of tensorator, inverse and braiding equations
is proper. The criterion does not require a positive ribbon or an invertible S.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory DavydovYetter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]

namespace ModularDataEquiv

variable {r : RibbonStructure C} {s : RibbonStructure D} (e : ModularDataEquiv k r s)
    (E : C ≌ D) [E.functor.Linear k]
    (a : SimpleClass.equivOfEquivalence E = e.labels)

include a in
omit [IsAlgClosed k] [E.functor.Linear k] in
theorem unit_image : Nonempty (𝟙_ D ≅ E.functor.obj (𝟙_ C)) :=
  SimpleClass.unit_image k e.labels E a e.unit

/-- The comparison of twist scalars is already part of the matching data. -/
theorem lifts_iff_labels : e.Lifts ↔ ∃ L : LinearBraidedEquivalence k C D,
    SimpleClass.equivOfEquivalence L.equiv = e.labels :=
  ⟨fun ⟨L,_,h⟩ => ⟨L,h⟩, fun ⟨L,h⟩ => e.lifts_of_braided L h⟩

include a in
theorem lifts_iff_braided : e.Lifts ↔ Nonempty E.functor.Braided :=
  e.lifts_iff_labels.trans (SimpleClass.braidedLift_iff k e.labels E a)

include a in
/-- The unknowns are two natural transformations in opposite directions. -/
theorem lifts_iff_zero :
    e.Lifts ↔ ∃ p, braidedDefect k E.functor p = 0 :=
  (e.lifts_iff_braided E a).trans (exists_braided_iff_zero k _ (e.unit_image E a))

include a in
/-- Any chosen linear model gives the same properness test. -/
theorem lifts_iff_proper : e.Lifts ↔ SimpleClass.braidedIdeal k E ≠ ⊤ :=
  e.lifts_iff_labels.trans (SimpleClass.braidedLift_iff_proper k e.labels E a e.unit)

/-- A linear model selected using only the permutation of simple objects. -/
abbrev linearEquivalence := SimpleClass.linearModel k e.labels

theorem linearEquivalence_labels :
    SimpleClass.equivOfEquivalence e.linearEquivalence = e.labels :=
  SimpleClass.linearModel_labels k e.labels

/-- A unit ideal is the obstruction to lifting the specified bijection. -/
def liftIdeal := SimpleClass.braidedLiftIdeal k e.labels

theorem lifts_iff_liftIdeal : e.Lifts ↔ e.liftIdeal ≠ ⊤ :=
  e.lifts_iff_proper _ e.linearEquivalence_labels

/-- Scalar entries can lose information about multiplicities in positive
characteristic. A discrepancy in the integers prevents every lift. -/
theorem liftIdeal_eq_top_of_multiplicity_ne {i j l : SimpleClass C}
    (h : fusionMultiplicity k i.rep j.rep l.rep ≠
      fusionMultiplicity k (e.labels i).rep (e.labels j).rep (e.labels l).rep) :
    e.liftIdeal = ⊤ := by
  apply not_ne_iff.mp
  intro p
  obtain ⟨F,_,a⟩ := e.lifts_iff_liftIdeal.mpr p
  apply h
  rw [← a]
  exact (FusionRulesEquiv.ofEquivalence k F.equiv).multiplicity i j l

end ModularDataEquiv
end CatLib
