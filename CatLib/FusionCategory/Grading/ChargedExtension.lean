/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:53:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FixedExtension
public import CatLib.FusionCategory.Grading.PicardNeutralCrossing

/-!
# Picard extensions with a prescribed braided neutral category

A choice of positive charge identifies the right action on each component
with the one coming from the braiding. Isomorphisms must respect both
the reassociation and these identifications.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P Q : PicardMultiplication k G B}

/-- The left and right lineators of each component intertwine the charges. -/
def PicardMultiplication.ProductIso.PreservesCharge (j : P.ProductIso Q)
    (b : P.NeutralCharge) (c : Q.NeutralCharge) : Prop :=
  ∀ g T m, μₗ (j.F g) T m ≫ (j.F g).map (b.iso g T m).hom =
    (c.iso g T ((j.F g).obj m)).hom ≫ μₗ (j.F g) (mop T) m

namespace FusionGrading

variable (k G B) [BraidedCategory B]

/-- A coherent multiplication with regular neutral component and
positive identification between the two actions of the base. -/
structure ChargedExtension where
  fixed : FixedExtension k G B
  charge : fixed.2.products.NeutralCharge
  positive : charge.Positive

variable {k G B}

/-- Equivalence of charged extensions is tested solely on the balanced products. -/
def ChargedExtension.Equivalent (X Y : ChargedExtension k G B) : Prop :=
  ∃ j : X.fixed.2.products.ProductIso Y.fixed.2.products,
    j.Intertwines X.fixed.2.associator.val Y.fixed.2.associator.val ∧
      j.PreservesCharge X.charge Y.charge

end FusionGrading
end CatLib
