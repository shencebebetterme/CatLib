/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:44:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GradedClasses
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Faithful gradings with a fixed neutral category

A marking identifies a prescribed fusion category `B` with the neutral
component `C₁` through a fully faithful linear tensor functor into `C`.
An equivalence of marked gradings intertwines the embeddings of `B`
by a monoidal natural isomorphism.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k : Type u} {G : Type*} [Field k] [IsAlgClosed k] [Group G]

/-- A full linear tensor embedding `B ⥤ C` with essential image `C₁`. -/
structure Model.Marking (X : Model k G) (B : Type (u+1)) [Category.{u} B] [FusionCategory k B] where
  functor : B ⥤ X.category.carrier
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [monoidal : functor.Monoidal]
  [full : functor.Full]
  [faithful : functor.Faithful]
  image (Y : X.category.carrier) :
    functor.essImage Y ↔ X.grading.component k X.category.carrier 1 Y

attribute [instance] Model.Marking.additive Model.Marking.linear Model.Marking.monoidal
  Model.Marking.full Model.Marking.faithful

variable (k G) (B : Type (u+1)) [Category.{u} B] [FusionCategory k B]

/-- A faithful `G`-grading together with a specified identification `B ≃ C₁`. -/
structure MarkedModel where
  model : Model k G
  marking : model.Marking B

namespace MarkedModel

/-- Equivalences preserve degrees and commute with the markings up to a
monoidal isomorphism `ι_X ⋙ e ≅ ι_Y`. -/
def equivalence : Setoid (MarkedModel k G B) where
  r X Y := ∃ e : X.model.grading.GradedEquivalence Y.model.grading,
    MonoidallyIsomorphic (X.marking.functor ⋙ e.equiv.functor) Y.marking.functor
  iseqv := by
    constructor
    · exact fun X => ⟨.refl _,MonoidallyIsomorphic.rightUnitor X.marking.functor⟩
    · rintro X Y ⟨e,h⟩
      let := e.equiv.inverseMonoidal
      exact ⟨e.symm, (h.symm.whiskerRight e.equiv.inverse).trans <|
        (MonoidallyIsomorphic.assoc X.marking.functor e.equiv.functor e.equiv.inverse).trans <|
        ((MonoidallyIsomorphic.unit e.equiv).symm.whiskerLeft X.marking.functor).trans
          (MonoidallyIsomorphic.rightUnitor X.marking.functor)⟩
    · rintro X Y Z ⟨e,h⟩ ⟨f,i⟩
      exact ⟨e.trans f,
        (MonoidallyIsomorphic.assoc X.marking.functor e.equiv.functor f.equiv.functor).symm.trans
          ((h.whiskerRight f.equiv.functor).trans i)⟩

/-- Classes of faithful gradings by `G` with fixed marked neutral category `B`. -/
abbrev Classes := Quotient (equivalence k G B)

variable {k G B}

/-- The class of the grading and its given embedding of `B`. -/
abbrev classOf (X : MarkedModel k G B) : Classes k G B := Quotient.mk _ X

/-- Two marked models determine the same class exactly when a graded
linear tensor equivalence respects their given neutral embeddings. -/
theorem classOf_eq_iff (X Y : MarkedModel k G B) :
    X.classOf = Y.classOf ↔
      ∃ e : X.model.grading.GradedEquivalence Y.model.grading,
        ∃ i : X.marking.functor ⋙ e.equiv.functor ≅ Y.marking.functor, i.hom.IsMonoidal :=
  Quotient.eq

end MarkedModel
end CatLib.FusionGrading
