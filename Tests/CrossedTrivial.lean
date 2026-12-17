/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:28:27 +08:00
-/
import CatLib.TensorCategory.Crossed.Trivial
import CatLib.TensorCategory.Crossed.TrivialGrading
import CatLib.TensorCategory.Crossed.Nondegenerate

/-! # Two routes from braided fusion categories to gauging

With the trivial action a homogeneous object detects the action on the
other factor. For the trivial grading every object is neutral, so ordinary
equivariantization is recovered and a nontrivial group gives degeneracy.
-/

noncomputable section
namespace Test.CrossedTrivial
open CategoryTheory MonoidalCategory CatLib
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] [BraidedCategory C]

section TrivialAction
variable {G : Type*} [CommGroup G] (γ : FusionGrading k C G)
attribute [local instance] CategoricalGroupAction.trivial MonoidalGroupAction.trivial
  TensorGroupAction.trivial

example (X Y : EquivariantObject G C) {g : G} (h : γ.component k C g X.obj) :
    letI := (CrossedBraiding.trivialAction γ).gauging
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom ≫ (Y.u g).hom ▷ X.obj :=
  CrossedBraiding.gauging_ofCentralSupport γ (fun _ _ => mul_comm _ _) X Y h

example [Fintype G] [CharZero k] : BraidedFusionCategory k (EquivariantObject G C) :=
  (CrossedBraiding.trivialAction γ).gaugedFusion

end TrivialAction

variable {G : Type*} [Group G] [CategoricalGroupAction G C] [TensorGroupAction k G C]
  [IsBraidedGroupAction G C]

example (X Y : EquivariantObject G C) :
    (CrossedBraiding.trivialGrading k C G).gaugedIso X Y =
      EquivariantObject.braidingIso X Y :=
  CrossedBraiding.gaugedIso_trivialGrading X Y

example [Finite G] [Nontrivial G] [CharZero k] :
    letI := (CrossedBraiding.trivialGrading k C G).gauging
    ¬ IsMugerNondegenerate (EquivariantObject G C) := by
  intro h
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨i,hi⟩ := (((CrossedBraiding.trivialGrading k C G).gauging_nondegenerate_iff).mp h).1 g
  exact hg hi.symm

#print axioms CatLib.CrossedBraiding.trivialAction
#print axioms CatLib.CrossedBraiding.nonempty_trivial_iff
#print axioms CatLib.CrossedBraiding.gauging_ofCentralSupport
#print axioms CatLib.CrossedBraiding.trivialGrading
#print axioms CatLib.CrossedBraiding.gaugedIso_trivialGrading

end Test.CrossedTrivial
