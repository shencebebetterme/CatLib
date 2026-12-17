/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:16:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeTransport

/-! # Composition and tensoring after transport to reference coordinates -/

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


variable (x y z t : FusionTree I)

def carry (f : x.obj P.line ⟶ y.obj P.line) : x.obj P.line ⟶ y.obj P.line :=
  (treeIso P (gauge b) x).hom ≫ f ≫ (treeIso P (gauge b) y).inv

omit [IsAlgClosed k] in
theorem carry_id : carry P b x x (𝟙 _) = 𝟙 _ := by
  rw [carry,Category.id_comp,Iso.hom_inv_id]

omit [IsAlgClosed k] in
theorem carry_comp (f : x.obj P.line ⟶ y.obj P.line) (g : y.obj P.line ⟶ z.obj P.line) :
    carry P b x z (f ≫ g) = carry P b x y f ≫ carry P b y z g := by
  simp only [carry,Category.assoc,Iso.inv_hom_id_assoc]

omit [IsAlgClosed k] in
theorem carry_tensor (f : x.obj P.line ⟶ y.obj P.line) (g : z.obj P.line ⟶ t.obj P.line) :
    carry P b (node x z) (node y t) (f ⊗ₘ g) =
      carry P b x y f ⊗ₘ carry P b z t g := by
  change (((treeIso P (gauge b) x).hom ⊗ₘ (treeIso P (gauge b) z).hom) ≫
        (tensorChange P (gauge b) (x.obj P.line) (z.obj P.line)).hom) ≫
      (f ⊗ₘ g) ≫ (tensorChange P (gauge b) (y.obj P.line) (t.obj P.line)).inv ≫
        ((treeIso P (gauge b) y).inv ⊗ₘ (treeIso P (gauge b) t).inv) = _
  rw [Category.assoc,← Category.assoc (tensorChange P _ _ _).hom,← tensorChange_natural,
    Category.assoc (f ⊗ₘ g),Iso.hom_inv_id_assoc,tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom,carry,carry]

omit [IsAlgClosed k] in
theorem carry_sum {J : Type} [Fintype J] (f : J → (x.obj P.line ⟶ y.obj P.line)) :
    carry P b x y (∑ j, f j) = ∑ j, carry P b x y (f j) := by
  simp only [carry,Preadditive.sum_comp,Preadditive.comp_sum]

omit [IsAlgClosed k] in
theorem carry_smul (a : k) (f : x.obj P.line ⟶ y.obj P.line) :
    carry P b x y (a • f) = a • carry P b x y f := by
  simp only [carry,Linear.smul_comp,Linear.comp_smul]

include hb

theorem carry_col (i : I) (j : x.slots (Active N) i) :
    carry P b (leaf i) x ((wordFrame P b x).col i j) =
      (wordFrame P (slotBasis N k) x).col i j := by
  rw [carry,col_tree P b hb,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  exact Category.id_comp _

theorem carry_row (i : I) (j : x.slots (Active N) i) :
    carry P b x (leaf i) ((wordFrame P b x).row i j) =
      (wordFrame P (slotBasis N k) x).row i j := by
  rw [carry,row_tree P b hb,Category.assoc,Iso.hom_inv_id_assoc]
  exact Category.comp_id _

theorem carry_unit (z : Pairs (x.slots (Active N)) (y.slots (Active N))) :
    carry P b x y ((wordFrame P b x).unitMap k (wordFrame P b y) z) =
      (wordFrame P (slotBasis N k) x).unitMap k (wordFrame P (slotBasis N k) y) z := by
  simp only [carry,unit_tree P b hb,Category.assoc,Iso.hom_inv_id_assoc,
    Iso.hom_inv_id,Category.comp_id]

end CatLib.Frobenius.BraidCoordinates
