/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:02:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotPaths

/-! # Recoupling coefficients on the reference path columns

The object and tensor functor of the graded model are independent
of its associator. We may therefore evaluate any recoupling on the
reference paths before applying a change of basis.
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
open Semisimple Filter

local notation "L" => GradedVec.line k

theorem enter_gen (a b c : I) (i : M) :
    component (enter P (slotBasis N k) a b c i) c (lineOne c) = gen N a b c i := by
  rw [enter]
  split
  · rename_i h
    exact slot_gen N k a b c ⟨i,h⟩
  · rename_i h
    simp [gen,Rules.pure,h]

variable (a b c d : I)

theorem left_gen (x : Path I M) :
    component (leftIn P (slotBasis N k) a b c d x) d (lineOne d) =
      N.leftPath a b c d x := by
  rw [leftIn,component_comp,enter_gen]
  change component (N.tensorHom (enter P (slotBasis N k) a b x.1 x.2.1) (𝟙 (L c))) d
    (gen N x.1 c d x.2.2) = _
  rw [gen,Rules.tensorHom_pure,enter_gen,component_id]
  rfl

theorem right_gen (x : Path I M) :
    component (rightIn P (slotBasis N k) a b c d x) d (lineOne d) =
      N.rightPath a b c d x := by
  rw [rightIn,component_comp,enter_gen]
  change component (N.tensorHom (𝟙 (L a)) (enter P (slotBasis N k) b c x.1 x.2.1)) d
    (gen N a x.1 d x.2.2) = _
  rw [gen,Rules.tensorHom_pure,enter_gen,component_id]
  rfl

theorem left_forward (A : N.Recoupling k) (x : Path I M) :
    leftIn P (slotBasis N k) a b c d x ≫ assocHom A (L a) (L b) (L c) =
      ∑ y, A.F a b c d x y • rightIn P (slotBasis N k) a b c d y := by
  apply (homFromLine d _).injective
  rw [map_sum]
  simp only [map_smul]
  change component (leftIn P (slotBasis N k) a b c d x ≫ assocHom A (L a) (L b) (L c)) d (lineOne (k := k) d) = _
  rw [component_comp,left_gen,leftPath]
  refine (Rules.assocHom_pure A (L a) (L b) (L c) a b c d x.1 x.2.1 x.2.2
    (lineOne a) (lineOne b) (lineOne c)).trans ?_
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (A.F a b c d x y • ·) (right_gen P a b c d y).symm

theorem right_backward (A : N.Recoupling k) (y : Path I M) :
    rightIn P (slotBasis N k) a b c d y ≫ assocInv A (L a) (L b) (L c) =
      ∑ x, A.G a b c d x y • leftIn P (slotBasis N k) a b c d x := by
  apply (homFromLine d _).injective
  rw [map_sum]
  simp only [map_smul]
  change component (rightIn P (slotBasis N k) a b c d y ≫ assocInv A (L a) (L b) (L c)) d (lineOne (k := k) d) = _
  rw [component_comp,right_gen,rightPath]
  refine (Rules.assocInv_pure A (L a) (L b) (L c) a b c d y.1 y.2.1 y.2.2
    (lineOne a) (lineOne b) (lineOne c)).trans ?_
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (A.G a b c d x y • ·) (left_gen P a b c d x).symm

end CatLib.Frobenius.BraidCoordinates
