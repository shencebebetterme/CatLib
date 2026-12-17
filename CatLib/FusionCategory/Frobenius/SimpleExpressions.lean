/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:19:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordSlots

/-! # Structural maps on simple words in all normalized frames -/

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

namespace WordExpression
variable (a c d : I)

theorem assoc :
    WordExpression P B (node (pairWord a c) (leaf d)) (node (leaf a) (pairWord c d))
      (fun _ => (α_ (P.line a) (P.line c) (P.line d)).hom) := by
  apply of_coordinates
  rintro ⟨l,i,j⟩
  obtain ⟨x,_,hx⟩ := left_slot P a c d l i
  obtain ⟨y,hy,hy'⟩ := right_slot P a c d l j
  refine (Structural.forward a c d l x y).congr ?_
  intro b hb
  rw [coord_apply,(hx b).1,(hy' b).2,Category.assoc,forward_coeff P a c d l b hb x y hy]

theorem assoc_inv :
    WordExpression P B (node (leaf a) (pairWord c d)) (node (pairWord a c) (leaf d))
      (fun _ => (α_ (P.line a) (P.line c) (P.line d)).inv) := by
  apply of_coordinates
  rintro ⟨l,i,j⟩
  obtain ⟨x,hx,hx'⟩ := left_slot P a c d l j
  obtain ⟨y,_,hy⟩ := right_slot P a c d l i
  refine (Structural.backward a c d l x y).congr ?_
  intro b hb
  rw [coord_apply,(hy b).1,(hx' b).2,Category.assoc,backward_coeff P a c d l b hb x y hx]

theorem crossing (j : J) :
    WordExpression P B (pairWord a c) (pairWord c a)
      (fun _ => ((B j).braiding (P.line a) (P.line c)).hom) := by
  apply of_coordinates
  rintro ⟨l,i,t⟩
  obtain ⟨x,hx⟩ := pair_slot P a c l i
  obtain ⟨y,hy⟩ := pair_slot P c a l t
  refine (Structural.crossing j (a,c,l,x.val,y.val)).congr ?_
  intro b hb
  rw [coord_apply,(hx b).1,(hy b).2,Category.assoc,braid_coeff P (B j) b hb]

end WordExpression
end CatLib.Frobenius.BraidCoordinates
