/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:15:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitFrames

/-! # Transport of all matrix units by the recursive tree isomorphism -/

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

variable (b : Bases N k) (hb : Normalized b)


def tensorChange (u : N.VertexGauge k) (X Y : P.Space) : X ⊗ Y ≅ X ⊗ Y :=
  tensorIso u X Y

omit [IsAlgClosed k] in
theorem tensorChange_natural (u : N.VertexGauge k) {X Y Z W : P.Space}
    (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g) ≫ (tensorChange P u Y W).hom =
      (tensorChange P u X Z).hom ≫ (f ⊗ₘ g) :=
  VertexGauge.natural u f g

def treeIso (u : N.VertexGauge k) : ∀ x : FusionTree I, x.obj P.line ≅ x.obj P.line
  | leaf _ => Iso.refl _
  | node x y => ((treeIso u x) ⊗ᵢ (treeIso u y)) ≪≫
      tensorChange P u (x.obj P.line) (y.obj P.line)

abbrev wordFrame (x : FusionTree I) :=
  x.frame (v := Active N) (L := P.line) k (labels P).1 (vertices P b)

variable (x y : FusionTree I)
include hb

theorem col_tree (i : I) (t : x.slots (Active N) i) :
    (wordFrame P b x).col i t =
      (wordFrame P (slotBasis N k) x).col i t ≫ (treeIso P (gauge b) x).hom := by
  induction x generalizing i with
  | leaf a =>
    simp only [treeIso,Iso.refl_hom,Category.comp_id,wordFrame,frame]
  | node x y hx hy =>
    change Paths (x.slots (Active N)) (y.slots (Active N)) (Active N) i at t
    obtain ⟨⟨⟨a,j⟩,⟨d,l⟩⟩,m⟩ := t
    change (vertices P b a d).col i m ≫
        ((wordFrame P b x).col a j ⊗ₘ (wordFrame P b y).col d l) =
      ((reference P a d).col i m ≫ ((wordFrame P (slotBasis N k) x).col a j ⊗ₘ
        (wordFrame P (slotBasis N k) y).col d l)) ≫
      (((treeIso P (gauge b) x).hom ⊗ₘ (treeIso P (gauge b) y).hom) ≫
        (tensorChange P (gauge b) (x.obj P.line) (y.obj P.line)).hom)
    rw [col P b hb,hx,hy,Category.assoc,Category.assoc,tensorHom_comp_tensorHom_assoc,
      tensorChange_natural]
    rfl

theorem row_tree (i : I) (t : x.slots (Active N) i) :
    (wordFrame P b x).row i t =
      (treeIso P (gauge b) x).inv ≫ (wordFrame P (slotBasis N k) x).row i t :=
  row_transport k (labels P).1 (wordFrame P (slotBasis N k) x) (wordFrame P b x)
    (treeIso P (gauge b) x) (col_tree P b hb x) i t

theorem unit_tree (z : Pairs (x.slots (Active N)) (y.slots (Active N))) :
    (wordFrame P b x).unitMap k (wordFrame P b y) z =
      (treeIso P (gauge b) x).inv ≫
        (wordFrame P (slotBasis N k) x).unitMap k (wordFrame P (slotBasis N k) y) z ≫
        (treeIso P (gauge b) y).hom := by
  rw [unitMap,unitMap,row_tree P b hb,col_tree P b hb,Category.assoc,Category.assoc]

theorem coord_tree (z : Pairs (x.slots (Active N)) (y.slots (Active N)))
    (f : x.obj P.line ⟶ y.obj P.line) :
    (wordFrame P b x).coord k (wordFrame P b y) z f =
      (wordFrame P (slotBasis N k) x).coord k (wordFrame P (slotBasis N k) y) z
        ((treeIso P (gauge b) x).hom ≫ f ≫ (treeIso P (gauge b) y).inv) := by
  simp only [coord_apply,col_tree P b hb,row_tree P b hb,Category.assoc]

end CatLib.Frobenius.BraidCoordinates
