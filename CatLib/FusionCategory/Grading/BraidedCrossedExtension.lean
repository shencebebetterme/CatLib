/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Neutral markings and lift isomorphisms follow quantum-topology 4934c65,
TensorCat/Picard/LiftedExtension.lean, using CatLib crossed categories.
-/
module

public import CatLib.FusionCategory.Grading.MarkedTranslations
public import CatLib.TensorCategory.Crossed.EquivalenceOperations

/-! # Braided crossed extensions with a prescribed action

A faithful crossed fusion category marked by a braided equivalence
from the given category determines a lift. Comparisons with any
prescribed lift are precisely the monoidal isomorphisms from this
associated lift, or equivalently, the compatible homogeneous crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CrossedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
universe u
variable (k : Type u) (G : Type*) [Field k] [IsAlgClosed k] [Group G]
    (C : Type*) [Category* C] [BraidedFusionCategory k C]

/-- A faithful crossed fusion category with a braided marking of its neutral component. -/
structure BraidedCrossedExtension where
  total : Gauging.Crossed.{u,u+1} k G
  faithful : total.grading.IsFaithful
  marking : letI := total.crossing.neutralBraided
            LinearBraidedEquivalence k C (total.grading.Component 1)

variable {k G C}
namespace BraidedCrossedExtension
variable (E : BraidedCrossedExtension k G C)

def inclusion : C ⥤ E.total.carrier :=
  letI := E.total.crossing.neutralBraided
  E.marking.equiv.functor ⋙ (E.total.grading.component k _ 1).ι

instance : E.inclusion.Monoidal := by
  let := E.total.crossing.neutralBraided
  unfold inclusion
  infer_instance
instance : E.inclusion.Full := by
  let := E.total.crossing.neutralBraided
  unfold inclusion
  infer_instance
instance : E.inclusion.Faithful := by
  let := E.total.crossing.neutralBraided
  unfold inclusion
  infer_instance
instance : E.inclusion.Additive := by
  let := E.total.crossing.neutralBraided
  unfold inclusion
  infer_instance
instance : E.inclusion.Linear k := by
  let := E.total.crossing.neutralBraided
  unfold inclusion
  infer_instance

variable [Finite G]

def translations : MarkedTranslations (k := k) G E.inclusion :=
  E.total.crossing.markedTranslations E.marking

abbrev classes : G →* BraidedAutEquivClass k C := E.translations.classes
abbrev associatedLift : BraidedAutEquivClass.Lift E.classes := E.translations.lift

/-- The actual marking compares the associated lift with the ambient tensor action. -/
def comparison : LiftComparison E.inclusion E.associatedLift.braidedFunctor :=
  E.translations.liftComparison

variable (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal]

theorem admits_lift_iff :
    Nonempty (LiftComparison E.inclusion L) ↔ MonoidallyIsomorphic E.associatedLift.braidedFunctor L :=
  E.translations.comparison_iff

/-- The equivalence of the actual comparison data, before taking classes. -/
def liftEquiv :
    {i : E.associatedLift.braidedFunctor ≅ L // i.hom.IsMonoidal} ≃
      E.total.crossing.LiftCrossing E.inclusion L :=
  E.comparison.changeEquiv.trans (E.total.crossing.liftCrossingEquiv E.faithful)

theorem crossing_iff :
    Nonempty (E.total.crossing.LiftCrossing E.inclusion L) ↔
      MonoidallyIsomorphic E.associatedLift.braidedFunctor L :=
  (E.total.crossing.liftCrossingEquiv E.faithful).symm.nonempty_congr.trans (E.admits_lift_iff L)

end BraidedCrossedExtension

/-- A choice of a comparison between the actual translations and the lift. -/
structure LiftedExtension (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal]
    where
  extension : BraidedCrossedExtension k G C
  lift : LiftComparison extension.inclusion L

end CatLib
