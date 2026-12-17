/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:06:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PathEntries

/-! # Naturality of the basis change on the two fusion trees -/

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

variable (u : N.VertexGauge k) (a b c d : I)

def leftMap : (P.line a ⊗ P.line b) ⊗ P.line c ⟶ (P.line a ⊗ P.line b) ⊗ P.line c :=
  ((show P.line a ⊗ P.line b ⟶ P.line a ⊗ P.line b from tensorator u (P.line a) (P.line b)) ⊗ₘ 𝟙 (P.line c)) ≫
    tensorator u (N.tensor (P.line a) (P.line b)) (P.line c)

def rightMap : P.line a ⊗ P.line b ⊗ P.line c ⟶ P.line a ⊗ P.line b ⊗ P.line c :=
  (𝟙 (P.line a) ⊗ₘ (show P.line b ⊗ P.line c ⟶ P.line b ⊗ P.line c from tensorator u (P.line b) (P.line c))) ≫
    tensorator u (P.line a) (N.tensor (P.line b) (P.line c))

omit [IsAlgClosed k] in
theorem forward_map :
    leftMap P u a b c ≫ (α_ (P.line a) (P.line b) (P.line c)).hom =
      Rules.assocHom (u • P.data) (P.line a) (P.line b) (P.line c) ≫ rightMap P u a b c := by
  rw [leftMap,Category.assoc]
  exact VertexGauge.associativity u (A := P.data) (B := u • P.data)
    (by intros; rw [Recoupling.smul_forward,gaugeForward,Slots.changeBasis_intertwines]) _ _ _

omit [IsAlgClosed k] in
theorem backward_map :
    rightMap P u a b c ≫ (α_ (P.line a) (P.line b) (P.line c)).inv =
      Rules.assocInv (u • P.data) (P.line a) (P.line b) (P.line c) ≫ leftMap P u a b c := by
  apply (cancel_mono (α_ (P.line a) (P.line b) (P.line c)).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,forward_map,← Category.assoc]
  rw [show Rules.assocInv (u • P.data) (P.line a) (P.line b) (P.line c) ≫
      Rules.assocHom (u • P.data) (P.line a) (P.line b) (P.line c) = 𝟙 _ from
        (Rules.associator (u • P.data) (P.line a) (P.line b) (P.line c)).inv_hom_id]
  exact (Category.id_comp _).symm

variable (B : Bases N k) (h : Normalized B)
include h

theorem enter_map (i : M) :
    enter P B a b c i =
      enter P (slotBasis N k) a b c i ≫ tensorator (gauge B) (P.line a) (P.line b) := by
  by_cases e : N.allows a b c i
  · simp only [enter,dite_eq_left e]
    exact col P B h a b c ⟨i,e⟩
  · simp [enter,e]

theorem leftIn_map (x : Path I M) :
    leftIn P B a b c d x =
      leftIn P (slotBasis N k) a b c d x ≫ leftMap P (gauge B) a b c := by
  rw [leftIn,leftIn,leftMap,enter_map P _ _ _ B h,enter_map P _ _ _ B h]
  rw [Category.assoc,Category.assoc,← Category.assoc (_ ⊗ₘ _),tensorHom_comp_tensorHom,Category.id_comp]
  have hn := VertexGauge.natural (gauge B) (enter P B a b x.1 x.2.1) (𝟙 (P.line c))
  rw [enter_map P _ _ _ B h] at hn
  congr 1
  exact hn.symm

theorem rightIn_map (y : Path I M) :
    rightIn P B a b c d y =
      rightIn P (slotBasis N k) a b c d y ≫ rightMap P (gauge B) a b c := by
  rw [rightIn,rightIn,rightMap,enter_map P _ _ _ B h,enter_map P _ _ _ B h]
  rw [Category.assoc,Category.assoc,← Category.assoc (_ ⊗ₘ _),tensorHom_comp_tensorHom,Category.id_comp]
  have hn := VertexGauge.natural (gauge B) (𝟙 (P.line a)) (enter P B b c y.1 y.2.1)
  rw [enter_map P _ _ _ B h] at hn
  congr 1
  exact hn.symm

theorem forward (x : Path I M) :
    leftIn P B a b c d x ≫ (α_ (P.line a) (P.line b) (P.line c)).hom =
      ∑ y, (gauge B • P.data).F a b c d x y • rightIn P B a b c d y := by
  rw [leftIn_map P _ _ _ _ B h,Category.assoc,forward_map,← Category.assoc,left_forward,
    Preadditive.sum_comp]
  simp only [Linear.smul_comp,rightIn_map P _ _ _ _ B h]

theorem backward (y : Path I M) :
    rightIn P B a b c d y ≫ (α_ (P.line a) (P.line b) (P.line c)).inv =
      ∑ x, (gauge B • P.data).G a b c d x y • leftIn P B a b c d x := by
  rw [rightIn_map P _ _ _ _ B h,Category.assoc,backward_map,← Category.assoc,right_backward,
    Preadditive.sum_comp]
  simp only [Linear.smul_comp,leftIn_map P _ _ _ _ B h]

end CatLib.Frobenius.BraidCoordinates
