/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:52:26 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPositiveCoherence
public import CatLib.FusionCategory.Morita.BrauerPicardNerve
public import CatLib.AlgebraicTopology.CategoricalGroup.Restriction

@[expose] public section

/-! # The Picard nerve

The pairings are balanced products compatible with the positive
action. Forgetting that condition gives a map of presentations to
the Brauer–Picard group. In particular both have the same scalar
action on reassociations.
-/

noncomputable section

namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory CategoricalGroup
open scoped CategoryTheory.Prod Classical
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open Simplicial Opposite

/-- A universal balanced pairing with its positive action condition. -/
abbrev Pairing (M N P : PicardModule k C) :=
  { T : PositivePairing M N P // IsModuleProduct.{u,u+1} T }

variable (k C)

/-- The product presentation uses actual relative tensor products. -/
def products : Products (PicardModule k C) kˣ where
  group := positiveCategoricalGroup k C
  Pairing := Pairing
  hom t := t.property.toHom
  onto f := by
    obtain ⟨t,h,w⟩ := IsModuleProduct.toHom_surjective f
    exact ⟨⟨t,h⟩,w⟩
  Cell a b c d := BrauerPicard.Cell a.val b.val c.val d.val
  square a b c d :=
    nonempty_subtype.trans (a.property.reassociation_iff b.property c.property d.property)
  act z x := z • x
  act_mul := mul_smul
  act_one := one_smul _
  act_transitive x y := BrauerPicard.Cell.existsUnique_smul x y

/-- Forget only the positive action data. -/
def forgetProducts : (products k C).Map (BrauerPicard.products k C) where
  obj := positiveBimodule
  pairing t := t.val
  cell x := x
  act _ _ := rfl

/-- The pentagon of the given balanced pairings and reassociations. -/
def pentagon : Pentagon (products k C) :=
  (forgetProducts k C).induced (BrauerPicard.pentagon k C)

/-- Nerve of the Picard group of a braided fusion category. -/
abbrev nerve : SSet.{u+2} := (pentagon k C).nerve

theorem kanComplex : SSet.KanComplex (nerve k C) := (pentagon k C).kanComplex

/-- A regular representative with a chosen normalized pairing. -/
def vertex : (nerve k C) _⦋0⦌ :=
  let w := (products k C).onto (λ_ (𝟙_ (PicardModule k C))).hom
  (pentagon k C).vertex w.choose w.choose_spec

def space : PointedTopCat.{u+2} := SSet.pointedRealization (X := nerve k C) (vertex k C)

theorem pathConnected : PathConnectedSpace (space k C).right :=
  (pentagon k C).pathConnected (vertex k C)

variable {k C} in
/-- A Picard diagram as a Brauer–Picard diagram with the same
balanced functors and associators. -/
def forgetDiagram {J : Type*} [Category* J] (x : (pentagon k C).Diagram J) :
    (BrauerPicard.pentagon k C).Diagram J :=
  (forgetProducts k C).diagram (BrauerPicard.pentagon k C) x

end CatLib.PicardModule
