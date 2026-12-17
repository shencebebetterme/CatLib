/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:27:37 +08:00
-/
import CatLib.TwoCategory.Structural.Connected.Presentation
import CatLib.TwoCategory.Structural.Connected.Unit

/-! # Components, separability, and reconstruction from braided loops -/

noncomputable section
open CategoryTheory Bicategory CatLib CatLib.TwoCategory
universe w v u t
variable {k : Type t} [Field k]

section Local
variable {B : Type u} [Bicategory.{w,v} B] {G X : B} [HasAdjoints B]

example (c : Condensation G X) : IsSeparableAlgebraObject c.algebra.X :=
  c.algebra_separable

example (c : Condensation G X) :
    ∃ (f : G ⟶ X) (g : X ⟶ G), Nonempty (SeparableAdjunction f g) :=
  condenses_iff_separable.mp ⟨c⟩

variable [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B]

attribute [local instance] Comparison.action
example (c : Condensation G X) :
    ModuleEquivalence (EndMonoidal G) (G ⟶ X) (RightModules c.algebra.X) :=
  c.presentation k

example (c : Condensation G X) (Y : B) :
    (Comparison.onHom G k X Y).IsEquivalence := c.onHom k Y

example [SimpleObject X] (p : Linked G X) :
    AreCategoricallyMoritaEquivalent.{v,w} k (EndMonoidal G) (EndMonoidal X) :=
  p.morita k

example [SimpleObject G] [SimpleObject X] [IsAlgClosed k] (p : Linked G X) :
    HaveEquivalentCenters k (EndMonoidal G) (EndMonoidal X) :=
  p.equivalentCenters k

end Local

section Presentations
variable {B : Type u} [Bicategory.{w,max v w} B] {G X Y : B} [HasAdjoints B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B]
attribute [local instance] Condensation.leftColimits Condensation.rightColimits

include k in
example (c : Condensation G X) (d : Condensation G Y) :
    Nonempty (Bicategory.Equivalence X Y) ↔ AlgebraMoritaEquivalent c.algebra d.algebra :=
  c.equivalent_iff_morita k d

end Presentations

section Fusion
variable {B : Type u} [Bicategory.{w,max v w} B] [Strict B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    {G : Gray.MonoidStructure B} (h : Gray.IsFusion k G)

include h in
example : Gray.IsFusion k G.unitComponent ∧ Connected (Component G.unit) :=
  ⟨h.unitComponent,h.connected_unitComponent⟩

example (X Y : Component G.unit) :
    (G.unitComponent.tensor.obj (X,Y)).obj = G.tensor.obj (X.obj,Y.obj) := rfl

variable [IsAlgClosed k] [CharZero k]

example : BraidedFusionCategory k (EndMonoidal G.unit) := h.braidedLoops

example : Biequivalence (Component G.unit)
    (ModCat.{w,max v w} k (EndMonoidal G.unit)) := h.componentReconstruction

example (X : Component G.unit) :
    (h.componentReconstruction.functor.obj X).carrier = (G.unit ⟶ X.obj) :=
  h.componentReconstruction_obj X

example : letI := h.finite
    IsBiequivalence (Comparison.pseudofunctor G.unit k) ↔ Connected B :=
  h.reconstruction_iff

end Fusion

#print axioms Condensation.onHom
#print axioms Condensation.separable
#print axioms condenses_iff_separable
#print axioms Condensation.algebra_separable
#print axioms Condensation.presentation
#print axioms Condensation.equivalent_iff_modules
#print axioms Condensation.equivalent_iff_morita
#print axioms Condensation.morita_of_same_target
#print axioms Linked.morita
#print axioms Linked.equivalentCenters
#print axioms Component.complete
#print axioms Component.sums
#print axioms Component.connected
#print axioms Component.finiteSimples
#print axioms Component.inclusion_iff
#print axioms Component.reconstructionOfSeparable
#print axioms Component.comparisonEndMonoidal
#print axioms Gray.MonoidStructure.unitComponent
#print axioms Gray.MonoidStructure.DualPair.right_condenses
#print axioms Gray.MonoidStructure.DualPair.left_condenses
#print axioms Gray.IsFusion.unitComponent
#print axioms Gray.IsFusion.connected_unitComponent
#print axioms Gray.IsFusion.regularLoops
#print axioms Gray.IsFusion.componentReconstruction
#print axioms Gray.IsFusion.regularLoops_functor
#print axioms Gray.IsFusion.reconstruction_iff
