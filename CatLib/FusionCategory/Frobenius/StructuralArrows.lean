/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:33:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OperationEntries
public import CatLib.FusionCategory.Frobenius.StructuralWords
public import CatLib.FusionCategory.Frobenius.UnitExpressions
import Mathlib.Tactic.DeriveCountable

/-! # Fixed structural operations in the word presentation

Crossings can include the reverse braiding as a separate family member.
The two vacuum scalings record the actual choices of cups and caps.
Only their nonvanishing is used for comparison of frames.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple Filter FusionCenter
attribute [local instance] RigidForm.rigid

variable {J : Type} (B : J → BraidedCategory P.Space)
open Reynolds
variable (cup cap : I → kˣ)

inductive Move (I J : Type) where
  | assoc (x y z : FusionTree I)
  | assocInv (x y z : FusionTree I)
  | left (x : FusionTree I)
  | leftInv (x : FusionTree I)
  | right (x : FusionTree I)
  | rightInv (x : FusionTree I)
  | crossing (j : J) (x y : FusionTree I)
  | cup (a : I)
  | cap (a : I)
  deriving Countable

def structuralArrows : Move I J → FusionTree.Arrow P.line
  | .assoc x y z => ⟨node (node x y) z,node x (node y z),
      (α_ (x.obj P.line) (y.obj P.line) (z.obj P.line)).hom⟩
  | .assocInv x y z => ⟨node x (node y z),node (node x y) z,
      (α_ (x.obj P.line) (y.obj P.line) (z.obj P.line)).inv⟩
  | .left x => ⟨node (leaf N.unit) x,x,(λ_ (x.obj P.line)).hom⟩
  | .leftInv x => ⟨x,node (leaf N.unit) x,(λ_ (x.obj P.line)).inv⟩
  | .right x => ⟨node x (leaf N.unit),x,(ρ_ (x.obj P.line)).hom⟩
  | .rightInv x => ⟨x,node x (leaf N.unit),(ρ_ (x.obj P.line)).inv⟩
  | .crossing j x y => ⟨node x y,node y x,((B j).braiding (x.obj P.line) (y.obj P.line)).hom⟩
  | .cup a => ⟨leaf N.unit,pairWord a (P.dual a),
      (cup a).val • (reference P a (P.dual a)).col N.unit (vacuumSlot P a)⟩
  | .cap a => ⟨pairWord a (P.dual a),leaf N.unit,
      (cap a).val • (reference P a (P.dual a)).row N.unit (vacuumSlot P a)⟩

theorem structural_arrows :
    FixedExpressions P B (structuralArrows P B cup cap) := by
  intro s
  cases s with
  | assoc x y z => exact WordExpression.assoc_words P B x y z
  | assocInv x y z => exact WordExpression.assoc_inv_words P B x y z
  | left x => exact (WordExpression.left_unit P B x).1
  | leftInv x => exact (WordExpression.left_unit P B x).2
  | right x => exact (WordExpression.right_unit P B x).1
  | rightInv x => exact (WordExpression.right_unit P B x).2
  | crossing j x y => exact WordExpression.braid_words P B x y j
  | cup a => exact (WordExpression.vacuum_col P B a).smul (.const (cup a).val)
  | cap a => exact (WordExpression.vacuum_row P B a).smul (.const (cap a).val)

variable {d : FusionTree I × FusionTree I → ℕ} (base : Lattice k P.line d)
    (p : PivotalStructure P.Space) (δ : k)

def wordTensors := operations base p δ (structuralArrows P B cup cap)

theorem word_entries :
    ∀ o i j, Structural P B (fun b =>
      (wordTensors P B cup cap base p δ o).block (frameChange P base b) i j) :=
  operation_entries P B base p δ _ (structural_arrows P B cup cap)

end CatLib.Frobenius.BraidCoordinates
