/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:07:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PathTransport

/-! # Extracting both directions of recoupling from categorical composites -/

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


variable (a b c d : I) (B : Bases N k) (h : Normalized B)
include h

theorem forward_coeff (x y : Path I M) (hy : N.rightValid a b c d y) :
    simpleScalar k (P.line d) (leftIn P B a b c d x ≫
      (α_ (P.line a) (P.line b) (P.line c)).hom ≫ rightOut P B a b c d y) =
        (gauge B • P.data).F a b c d x y := by
  rw [← Category.assoc,forward P _ _ _ _ B h,Preadditive.sum_comp,Finset.sum_eq_single y]
  · rw [Linear.smul_comp,right_orthogonal P B a b c d y y hy,ite_eq_left rfl]
    exact (simpleScalar k (P.line d)).apply_symm_apply _
  · intro t _ ht
    rw [Linear.smul_comp,right_orthogonal P B a b c d t y hy,ite_eq_right ht,smul_zero]
  · simp

theorem backward_coeff (x y : Path I M) (hx : N.leftValid a b c d x) :
    simpleScalar k (P.line d) (rightIn P B a b c d y ≫
      (α_ (P.line a) (P.line b) (P.line c)).inv ≫ leftOut P B a b c d x) =
        (gauge B • P.data).G a b c d x y := by
  rw [← Category.assoc,backward P _ _ _ _ B h,Preadditive.sum_comp,Finset.sum_eq_single x]
  · rw [Linear.smul_comp,left_orthogonal P B a b c d x x hx,ite_eq_left rfl]
    exact (simpleScalar k (P.line d)).apply_symm_apply _
  · intro t _ ht
    rw [Linear.smul_comp,left_orthogonal P B a b c d t x hx,ite_eq_right ht,smul_zero]
  · simp

end CatLib.Frobenius.BraidCoordinates
