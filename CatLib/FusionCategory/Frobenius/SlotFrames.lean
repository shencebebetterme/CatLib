/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:56:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotGauge
public import CatLib.FusionCategory.Frobenius.RowTransport

/-! # Slot frames on the graded model of a fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

local instance line_simple (a : I) : Simple (P.line a) := GradedVec.simple_line k a

omit [IsAlgClosed k] in
theorem labels : Function.Bijective (fun i => SimpleClass.of (P.line i)) :=
  (GradedVec.simpleClassEquiv (G := I) k).bijective

def vertices (b : Bases N k) : Vertices (k := k) P.line (Active N) :=
  fun a d => fromBases (labels P) (fun c => b a d c)

abbrev reference := vertices P (slotBasis N k)

variable {d : FusionTree I × FusionTree I → ℕ}
    (e : ∀ i j l, Vertex d i j l ≃ Active N i j l)
    (l : Lattice k P.line d)

def moving : Bases N k := fun i j t =>
  if i = N.unit ∨ j = N.unit then slotBasis N k i j t
  else (l (leaf t) (node (leaf i) (leaf j))).reindex (e i j t)

omit [IsAlgClosed k] in
theorem moving_normalized : Normalized (moving P e l) := by
  intro i j t h
  simp [moving,h]

theorem moving_frame :
    vertices P (moving P e l) = FusionTree.normalized (k := k) (L := P.line) (d := d) (v := Active N) (labels P) N.unit (reference P) e l := by
  funext i j
  by_cases h : i = N.unit ∨ j = N.unit <;> simp [normalized,vertices,reference,moving,h]

theorem col (b : Bases N k) (hb : Normalized b) (a d c : I) (i : Active N a d c) :
    (vertices P b a d).col c i =
      (reference P a d).col c i ≫ tensorator (gauge b) (P.line a) (P.line d) :=
  (gauge_slot b hb a d c i).symm

theorem row (b : Bases N k) (hb : Normalized b) (a d c : I) (i : Active N a d c) :
    (vertices P b a d).row c i =
      tensorator (gauge b)⁻¹ (P.line a) (P.line d) ≫ (reference P a d).row c i := by
  exact row_transport k (labels P).1 (reference P a d) (vertices P b a d)
    (tensorIso (gauge b) (P.line a) (P.line d)) (col P b hb a d) c i

end CatLib.Frobenius.BraidCoordinates
