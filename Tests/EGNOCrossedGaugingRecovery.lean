/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:58:45 +08:00
-/
import CatLib.TensorCategory.Crossed.RecoverCrossing

open CategoryTheory CatLib
noncomputable section
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]

example {γ : FusionGrading k C G} (B : CrossedBraiding γ) {g : G} {X : C}
    (hx : γ.component k C g X) (Y : C) :
    CrossedBraiding.crossingEntry B.gauging g X Y = (B.cross hx Y).hom :=
  B.crossingEntry_gauging hx Y

example : Function.Injective
    (fun t : Σ δ : FusionGrading k C G, CrossedBraiding δ => t.2.gauging) :=
  CrossedBraiding.gauging_injective

#print axioms CrossedBraiding.induction_column
#print axioms CrossedBraiding.crossingEntry_gauging
#print axioms CrossedBraiding.crossingEntry_gauging_ne
#print axioms CrossedBraiding.degree_eq_of_gauging_eq
#print axioms CrossedBraiding.gauging_injective
