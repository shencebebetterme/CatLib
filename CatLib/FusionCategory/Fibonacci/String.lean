/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:50:50 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Recouple

/-! # The two-step relations within one normalized string

The recoupling laws transport to every isomorphism specifying the
increasing edge of a string.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

variable {X Y m n p q : C}

namespace Local

variable (a : Local X)

@[reassoc] theorem cupL_nat (f : n ⟶ p) :
    a.cupL n ≫ X ◁ X ◁ f = f ≫ a.cupL p := by
  unfold cupL
  rw [Category.assoc,Category.assoc,← associator_naturality_right,
    ← whisker_exchange_assoc,leftUnitor_inv_naturality_assoc]

@[reassoc] theorem trL_nat (f : n ⟶ p) :
    a.trL n ≫ X ◁ X ◁ f = X ◁ f ≫ a.trL p := by
  unfold trL
  rw [Category.assoc,← associator_naturality_right,← whisker_exchange_assoc]

@[reassoc] theorem cupR_nat (f : n ⟶ p) :
    a.cupR n ≫ f ▷ X ▷ X = f ≫ a.cupR p := by
  unfold cupR
  rw [Category.assoc,Category.assoc,← associator_inv_naturality_left,
    whisker_exchange_assoc,rightUnitor_inv_naturality_assoc]

@[reassoc] theorem trR_nat (f : n ⟶ p) :
    a.trR n ≫ f ▷ X ▷ X = f ▷ X ≫ a.trR p := by
  unfold trR
  rw [Category.assoc,← associator_inv_naturality_left,whisker_exchange_assoc]

end Local

namespace Left
variable (l : Left X m n)
local notation "D" => l.localData

@[reassoc] theorem down_hom : l.down.i ≫ X ◁ l.e.hom = (D).cupL m := by
  simp only [down,Local.cupL,Category.assoc,← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,Category.comp_id]

@[reassoc] theorem loop_hom : l.loop.i ≫ X ◁ l.e.hom = l.e.hom ≫ (D).trL m := by
  simp only [loop,Local.trL,Category.assoc,← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,Category.comp_id]

theorem unit : l.down.i ≫ X ◁ l.loop.i = l.down.i ≫ (D).trL n := by
  apply (cancel_mono (X ◁ X ◁ l.e.hom)).mp
  rw [Category.assoc,← whiskerLeft_comp,loop_hom,whiskerLeft_comp,← Category.assoc,down_hom,
    Category.assoc,Local.trL_nat,← Category.assoc,down_hom,Local.unitL]

theorem stay : l.loop.i ≫ X ◁ l.loop.i =
    (D).cupL n + (-alpha) • (l.loop.i ≫ (D).trL n) := by
  apply (cancel_mono (X ◁ X ◁ l.e.hom)).mp
  rw [Category.assoc,← whiskerLeft_comp,loop_hom,whiskerLeft_comp,← Category.assoc,loop_hom,
    Preadditive.add_comp,Linear.smul_comp,Local.cupL_nat,Category.assoc,Category.assoc,
    Local.trL_nat,← Category.assoc l.loop.i,loop_hom,Category.assoc,Local.stayL,
    Preadditive.comp_add,Linear.comp_smul]

theorem move : l.e.hom ≫ X ◁ l.down.i =
    alpha • (D).cupL n + alpha • (l.loop.i ≫ (D).trL n) := by
  apply (cancel_mono (X ◁ X ◁ l.e.hom)).mp
  rw [Category.assoc,← whiskerLeft_comp,down_hom,Preadditive.add_comp,
    Linear.smul_comp,Linear.smul_comp,Local.cupL_nat,Category.assoc,
    Local.trL_nat,← Category.assoc l.loop.i,loop_hom,Category.assoc,
    Local.moveL,Preadditive.comp_add,Linear.comp_smul,Linear.comp_smul]

end Left

namespace Right
variable (r : Right Y m n)
local notation "D" => r.localData

@[reassoc] theorem down_hom : r.down.i ≫ r.e.hom ▷ Y = (D).cupR m := by
  simp only [down,Local.cupR,Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.comp_id]

@[reassoc] theorem loop_hom : r.loop.i ≫ r.e.hom ▷ Y = r.e.hom ≫ (D).trR m := by
  simp only [loop,Local.trR,Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.comp_id]

theorem stay : r.loop.i ≫ r.loop.i ▷ Y =
    (D).cupR n + (-alpha) • (r.loop.i ≫ (D).trR n) := by
  apply (cancel_mono (r.e.hom ▷ Y ▷ Y)).mp
  rw [Category.assoc,← comp_whiskerRight,loop_hom,comp_whiskerRight,← Category.assoc,loop_hom,
    Preadditive.add_comp,Linear.smul_comp,Local.cupR_nat,Category.assoc,Category.assoc,
    Local.trR_nat,← Category.assoc r.loop.i,loop_hom,Category.assoc,Local.stayR,
    Preadditive.comp_add,Linear.comp_smul]

end Right
end CatLib.Fibonacci
