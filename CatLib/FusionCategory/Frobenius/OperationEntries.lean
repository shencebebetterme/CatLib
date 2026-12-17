/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:32:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordOperations
public import CatLib.FusionCategory.Frobenius.NumberedFrames

/-! # Structural formulas for the packed operations on all words -/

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
variable {d : FusionTree I × FusionTree I → ℕ} (base : Lattice k P.line d)
    (p : PivotalStructure P.Space) (δ : k) {S : Type} (ar : S → FusionTree.Arrow P.line)

theorem packed_structural {R T : Type} {a : GroupTuple d k → R → T → k}
    (q : PackedBlock a)
    (h : ∀ i j, Structural P B (fun b => a (frameChange P base b) i j)) :
    ∀ i j, Structural P B (fun b => q.tensor.block (frameChange P base b) i j) :=
  fun i j => (h (q.out i) (q.inp j)).congr fun _ _ => (q.block _ i j).symm

def FixedExpressions := ∀ s,
    WordExpression P B (ar s).src (ar s).tgt (fun _ => (ar s).hom)

theorem operation_entries (h : FixedExpressions P B ar) :
    ∀ o i j, Structural P B (fun b =>
      (operations base p δ ar o).block (frameChange P base b) i j) := by
  intro o
  cases o with
  | id x =>
    rw [operations]
    apply packed_structural
    exact fun i _ => repr_expression P B base x x (WordExpression.identity P B x) i
  | comp x y z =>
    rw [operations]
    apply packed_structural
    exact fun i j => comp_entry P B base x y z j.1 j.2 i
  | tensor x y z t =>
    rw [operations]
    apply packed_structural
    exact fun i j => tensor_entry P B base x y z t j.1 j.2 i
  | trace x y =>
    rw [operations]
    apply packed_structural
    exact fun _ j => trace_entry P B base x y p j.1 j.2
  | inverse x y =>
    rw [operations]
    apply packed_structural
    exact fun i _ => inverse_expression P B base x y p i.1 i.2 δ
  | fixed s =>
    rw [operations]
    apply packed_structural
    exact fun i _ => repr_expression P B base (ar s).src (ar s).tgt (h s) i

end CatLib.Frobenius.BraidCoordinates
