/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:20:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleExpressions

/-! # Unit and vacuum vertices in the moving coordinates -/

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

def vertexPath (a c d : I) (i : Active N a c d) : (pairWord a c).slots (Active N) d :=
  (show Paths ((leaf a).slots (Active N)) ((leaf c).slots (Active N)) (Active N) d from
    ⟨(⟨a,PLift.up rfl⟩,⟨c,PLift.up rfl⟩),i⟩)

theorem unit_vertex (a c : I) (h : a = N.unit ∨ c = N.unit) (b : Bases N k)
    (hb : Normalized b) : vertices P b a c = reference P a c := by
  have he : b a c = slotBasis N k a c := funext fun t => hb a c t h
  unfold reference vertices
  rw [he]

omit [IsAlgClosed k] in
theorem unique_vacuum (a : I) (i : Active N a (P.dual a) N.unit) :
    i = vacuumSlot P a := by
  apply Subtype.ext
  simpa [vacuumSlot,Vacuum.allowed P a] using i.property

namespace WordExpression

theorem unit_col (a c : I) (h : a = N.unit ∨ c = N.unit)
    (d : I) (i : Active N a c d) :
    WordExpression P B (leaf d) (pairWord a c) (fun _ => (reference P a c).col d i) := by
  refine (column P B (pairWord a c) d (vertexPath a c d i)).congr ?_
  intro b hb
  simp [wordFrame,frame,vertexPath,pairWord,TreeFrame.join,lower,initial,unit_vertex P a c h b hb]

theorem unit_row (a c : I) (h : a = N.unit ∨ c = N.unit)
    (d : I) (i : Active N a c d) :
    WordExpression P B (pairWord a c) (leaf d) (fun _ => (reference P a c).row d i) := by
  refine (row P B (pairWord a c) d (vertexPath a c d i)).congr ?_
  intro b hb
  simp [wordFrame,frame,vertexPath,pairWord,TreeFrame.join,upper,initial,unit_vertex P a c h b hb]

theorem vacuum_col (a : I) :
    WordExpression P B (leaf N.unit) (pairWord a (P.dual a))
      (fun _ => (reference P a (P.dual a)).col N.unit (vacuumSlot P a)) := by
  apply of_coordinates
  rintro ⟨t,i,j⟩
  have ht := (show PLift (t = N.unit) from i).down
  subst t
  obtain ⟨s,hs⟩ := pair_slot P a (P.dual a) N.unit j
  rw [unique_vacuum P a s] at hs
  refine (Structural.cap a).congr ?_
  intro b hb
  rw [coord_apply,(hs b).2]
  change _ = simpleScalar k (P.line N.unit) ((𝟙 _ ≫ _) ≫ _)
  rw [Category.id_comp,vertex_backward P b hb]
  rfl

theorem vacuum_row (a : I) :
    WordExpression P B (pairWord a (P.dual a)) (leaf N.unit)
      (fun _ => (reference P a (P.dual a)).row N.unit (vacuumSlot P a)) := by
  apply of_coordinates
  rintro ⟨t,i,j⟩
  have ht := (show PLift (t = N.unit) from j).down
  subst t
  obtain ⟨s,hs⟩ := pair_slot P a (P.dual a) N.unit i
  rw [unique_vacuum P a s] at hs
  refine (Structural.cup a).congr ?_
  intro b hb
  rw [coord_apply,(hs b).1]
  change _ = simpleScalar k (P.line N.unit) ((_ ≫ _) ≫ 𝟙 _)
  rw [Category.comp_id,vertex_forward P b hb]
  rfl

end WordExpression
end CatLib.Frobenius.BraidCoordinates
