/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:20:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumExpressions

/-! # Naturality promotes simple structural formulas to arbitrary words -/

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

open MonoidalPreadditive BraidedCategory

abbrev EndPath (N : Rules I M) (x : FusionTree I) := Ends (x.slots (Active N))

theorem resolution (b : Bases N k) (x : FusionTree I) :
    ∑ i : EndPath N x, (wordFrame P b x).row i.1 i.2 ≫ (wordFrame P b x).col i.1 i.2 =
      𝟙 (x.obj P.line) := by
  rw [Fintype.sum_sigma]
  exact (wordFrame P b x).total

namespace WordExpression
variable (x y z : FusionTree I)


theorem braid_words (j : J) :
    WordExpression P B (node x y) (node y x)
      (fun _ => ((B j).braiding (x.obj P.line) (y.obj P.line)).hom) := by
  let : BraidedCategory P.Space := B j
  refine (sum fun i : EndPath N x => sum fun t : EndPath N y =>
    ((row P B x i.1 i.2).tensor (row P B y t.1 t.2)).comp
      ((crossing P B i.1 t.1 j).comp
        ((column P B y t.1 t.2).tensor (column P B x i.1 i.2)))).congr ?_
  intro b _
  simp only [← braiding_naturality,← Category.assoc,tensorHom_comp_tensorHom,
    ← Preadditive.sum_comp,← tensor_sum,← sum_tensor,resolution,id_tensorHom_id,Category.id_comp]

theorem assoc_words :
    WordExpression P B (node (node x y) z) (node x (node y z))
      (fun _ => (α_ (x.obj P.line) (y.obj P.line) (z.obj P.line)).hom) := by
  refine (sum fun i : EndPath N x => sum fun t : EndPath N y => sum fun l : EndPath N z =>
    (((row P B x i.1 i.2).tensor (row P B y t.1 t.2)).tensor (row P B z l.1 l.2)).comp
      ((assoc P B i.1 t.1 l.1).comp
        ((column P B x i.1 i.2).tensor
          ((column P B y t.1 t.2).tensor (column P B z l.1 l.2))))).congr ?_
  intro b _
  simp only [← MonoidalCategory.associator_naturality,← Category.assoc,tensorHom_comp_tensorHom,
    ← Preadditive.sum_comp,← tensor_sum,← sum_tensor,resolution,id_tensorHom_id,Category.id_comp]

theorem assoc_inv_words :
    WordExpression P B (node x (node y z)) (node (node x y) z)
      (fun _ => (α_ (x.obj P.line) (y.obj P.line) (z.obj P.line)).inv) := by
  refine (sum fun i : EndPath N x => sum fun t : EndPath N y => sum fun l : EndPath N z =>
    ((row P B x i.1 i.2).tensor ((row P B y t.1 t.2).tensor (row P B z l.1 l.2))).comp
      ((assoc_inv P B i.1 t.1 l.1).comp
        (((column P B x i.1 i.2).tensor (column P B y t.1 t.2)).tensor
          (column P B z l.1 l.2)))).congr ?_
  intro b _
  simp only [← associator_inv_naturality,← Category.assoc,tensorHom_comp_tensorHom,
    ← Preadditive.sum_comp,← tensor_sum,← sum_tensor,resolution,id_tensorHom_id,Category.id_comp]

end WordExpression
end CatLib.Frobenius.BraidCoordinates
