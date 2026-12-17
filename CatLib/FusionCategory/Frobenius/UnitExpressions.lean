/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:21:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordExpression

/-! # Unitors are fixed by transport to reference coordinates -/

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

omit [IsAlgClosed k] in
theorem of_iso {x y : FusionTree I} (e : x.obj P.line ≅ y.obj P.line)
    (h : ∀ u : N.VertexGauge k, (treeIso P u x).hom ≫ e.hom =
      e.hom ≫ (treeIso P u y).hom) :
    WordExpression P B x y (fun _ => e.hom) ∧ WordExpression P B y x (fun _ => e.inv) := by
  constructor
  · refine (Expansion.fixed e.hom).congr ?_
    intro b _
    rw [carry,← Category.assoc,h,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · refine (Expansion.fixed e.inv).congr ?_
    intro b _
    apply (cancel_epi e.hom).mp
    rw [carry,← Category.assoc e.hom,← h,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,
      Iso.hom_inv_id]

omit [IsAlgClosed k] in
theorem left_unit (x : FusionTree I) :
    WordExpression P B (node (leaf N.unit) x) x (fun _ => (λ_ (x.obj P.line)).hom) ∧
    WordExpression P B x (node (leaf N.unit) x) (fun _ => (λ_ (x.obj P.line)).inv) := by
  refine of_iso P B (x := node (leaf N.unit) x) (y := x) (λ_ (x.obj P.line)) ?_
  intro u
  have h : (tensorChange P u (𝟙_ P.Space) (x.obj P.line)).hom ≫
      (λ_ (x.obj P.line)).hom = (λ_ (x.obj P.line)).hom := by
    have h := VertexGauge.left_unitality u (x.obj (C := P.Space) P.line)
    rw [Rules.tensorHom_id,Category.id_comp] at h
    exact h.symm
  change ((𝟙 (𝟙_ P.Space) ⊗ₘ (treeIso P u x).hom) ≫
    (tensorChange P u (𝟙_ P.Space) (x.obj P.line)).hom) ≫ (λ_ (x.obj P.line)).hom = _
  rw [Category.assoc,h,id_tensorHom]
  exact MonoidalCategory.leftUnitor_naturality _

omit [IsAlgClosed k] in
theorem right_unit (x : FusionTree I) :
    WordExpression P B (node x (leaf N.unit)) x (fun _ => (ρ_ (x.obj P.line)).hom) ∧
    WordExpression P B x (node x (leaf N.unit)) (fun _ => (ρ_ (x.obj P.line)).inv) := by
  refine of_iso P B (x := node x (leaf N.unit)) (y := x) (ρ_ (x.obj P.line)) ?_
  intro u
  have h : (tensorChange P u (x.obj P.line) (𝟙_ P.Space)).hom ≫
      (ρ_ (x.obj P.line)).hom = (ρ_ (x.obj P.line)).hom := by
    have h := VertexGauge.right_unitality u (x.obj (C := P.Space) P.line)
    rw [Rules.tensorHom_id,Category.id_comp] at h
    exact h.symm
  change (((treeIso P u x).hom ⊗ₘ 𝟙 (𝟙_ P.Space)) ≫
    (tensorChange P u (x.obj P.line) (𝟙_ P.Space)).hom) ≫ (ρ_ (x.obj P.line)).hom = _
  rw [Category.assoc,h,MonoidalCategory.tensorHom_id]
  exact MonoidalCategory.rightUnitor_naturality _

end WordExpression
end CatLib.Frobenius.BraidCoordinates
