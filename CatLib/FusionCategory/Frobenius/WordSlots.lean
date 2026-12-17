/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:18:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordExpression

/-! # Decoding paths in trees with two or three simple leaves -/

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

abbrev pairWord (a c : I) := node (leaf a) (leaf c)

theorem pair_slot (a c d : I) (i : (pairWord a c).slots (Active N) d) :
    ∃ t : Active N a c d, ∀ b,
      (wordFrame P b (pairWord a c)).col d i = (vertices P b a c).col d t ∧
      (wordFrame P b (pairWord a c)).row d i = (vertices P b a c).row d t := by
  change Paths ((leaf a).slots (Active N)) ((leaf c).slots (Active N)) (Active N) d at i
  obtain ⟨⟨⟨x,u⟩,⟨y,v⟩⟩,t⟩ := i
  obtain rfl := (show PLift (x = a) from u).down
  obtain rfl := (show PLift (y = c) from v).down
  refine ⟨t,fun b => ?_⟩
  simp [pairWord,wordFrame,frame,initial,TreeFrame.join,lower,upper]

theorem left_slot (a c d l : I)
    (i : (node (pairWord a c) (leaf d)).slots (Active N) l) :
    ∃ x : Path I M, N.leftValid a c d l x ∧ ∀ b,
      (wordFrame P b (node (pairWord a c) (leaf d))).col l i = leftIn P b a c d l x ∧
      (wordFrame P b (node (pairWord a c) (leaf d))).row l i = leftOut P b a c d l x := by
  change Paths ((pairWord a c).slots (Active N)) ((leaf d).slots (Active N)) (Active N) l at i
  obtain ⟨⟨⟨x,u⟩,⟨y,v⟩⟩,t⟩ := i
  obtain rfl := (show PLift (y = d) from v).down
  obtain ⟨s,hs⟩ := pair_slot P a c x u
  refine ⟨(x,s.val,t.val),by simp [leftValid,s.property,t.property],fun b => ?_⟩
  change (vertices P b x y).col l t ≫ ((wordFrame P b (pairWord a c)).col x u ⊗ₘ 𝟙 _) = _ ∧
    ((wordFrame P b (pairWord a c)).row x u ⊗ₘ 𝟙 _) ≫ (vertices P b x y).row l t = _
  simp only [(hs b).1,(hs b).2,leftIn,leftOut,enter,leave,dite_eq_left t.property,
    dite_eq_left s.property, true_and]

theorem right_slot (a c d l : I)
    (i : (node (leaf a) (pairWord c d)).slots (Active N) l) :
    ∃ y : Path I M, N.rightValid a c d l y ∧ ∀ b,
      (wordFrame P b (node (leaf a) (pairWord c d))).col l i = rightIn P b a c d l y ∧
      (wordFrame P b (node (leaf a) (pairWord c d))).row l i = rightOut P b a c d l y := by
  change Paths ((leaf a).slots (Active N)) ((pairWord c d).slots (Active N)) (Active N) l at i
  obtain ⟨⟨⟨x,u⟩,⟨y,v⟩⟩,t⟩ := i
  obtain rfl := (show PLift (x = a) from u).down
  obtain ⟨s,hs⟩ := pair_slot P c d y v
  refine ⟨(y,s.val,t.val),by simp [rightValid,s.property,t.property],fun b => ?_⟩
  change (vertices P b x y).col l t ≫ (𝟙 _ ⊗ₘ (wordFrame P b (pairWord c d)).col y v) = _ ∧
    (𝟙 _ ⊗ₘ (wordFrame P b (pairWord c d)).row y v) ≫ (vertices P b x y).row l t = _
  simp only [(hs b).1,(hs b).2,rightIn,rightOut,enter,leave,dite_eq_left t.property,
    dite_eq_left s.property, true_and]

end CatLib.Frobenius.BraidCoordinates
