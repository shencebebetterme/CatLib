/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:09:49 +08:00
-/
module

public import CatLib.TensorCategory.Extension.UnitTranslationMap

/-!
# Transporting balanced translations through a monoidal functor

An identification of the translated units determines both lineators.
They respect all three moves, including balance between the two slots.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.BalancedMove
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {H K : Type*} [Category* H] [Category* K] [MonoidalCategory H] [MonoidalCategory K]
    (d : (ofMonoidal H).BalancedMove) (D : (ofMonoidal K).BalancedMove)
    [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (D.l X Y)]
    [∀ X Y, IsIso (d.b X Y)] [∀ X Y, IsIso (D.b X Y)]
    {J : H} {J' : K} (v : d.L.obj (𝟙_ H) ≅ J) (v' : D.L.obj (𝟙_ K) ≅ J')
    (F : H ⥤ K) [F.Monoidal] (e : J' ≅ F.obj J)

def changeLeft (x : H) : D.L.obj (F.obj x) ≅ F.obj (d.L.obj x) :=
  D.leftIso v' (F.obj x) ≪≫ whiskerRightIso e (F.obj x) ≪≫ μIso F J x ≪≫ (F.mapIso (d.leftIso v x)).symm

def changeRight (x : H) : D.R.obj (F.obj x) ≅ F.obj (d.R.obj x) :=
  D.rightIso v' (F.obj x) ≪≫ whiskerLeftIso (F.obj x) e ≪≫ μIso F x J ≪≫ (F.mapIso (d.rightIso v x)).symm

local notation "s" => changeLeft d D v v' F e
local notation "t" => changeRight d D v v' F e

section Left
omit [∀ X Y, IsIso (d.b X Y)] [∀ X Y, IsIso (D.b X Y)]

@[reassoc] theorem changeLeft_eq (x : H) :
    ((s) x).hom ≫ F.map (d.leftIso v x).hom =
      (D.leftIso v' (F.obj x)).hom ≫ e.hom ▷ F.obj x ≫ μ F J x := by
  simp [changeLeft]

@[reassoc] theorem changeLeft_natural {x y : H} (f : x ⟶ y) :
    D.L.map (F.map f) ≫ ((s) y).hom = ((s) x).hom ≫ F.map (d.L.map f) := by
  apply (cancel_mono (F.map (d.leftIso v y).hom)).mp
  rw [Category.assoc,changeLeft_eq,Category.assoc,← F.map_comp,d.leftIso_natural,
    F.map_comp,changeLeft_eq_assoc,D.leftIso_natural_assoc,whisker_exchange_assoc,μ_natural_right]

@[reassoc] theorem changeLeft_tensor (x y : H) :
    D.L.map (μ F x y) ≫ ((s) (x ⊗ y)).hom ≫ F.map (d.l x y) =
      D.l (F.obj x) (F.obj y) ≫ ((s) x).hom ▷ F.obj y ≫ μ F (d.L.obj x) y := by
  apply (cancel_mono (F.map ((d.leftIso v x).hom ▷ y ≫ (α_ J x y).hom))).mp
  simp only [Category.assoc]
  rw [← F.map_comp,d.leftIso_tensor,changeLeft_eq,D.leftIso_natural_assoc,F.map_comp,
    ← μ_natural_left_assoc,← comp_whiskerRight_assoc,changeLeft_eq]
  simp only [comp_whiskerRight,Category.assoc,associativity,associator_naturality_left_assoc,
    D.leftIso_tensor_assoc,whisker_exchange_assoc]

end Left

section Right
omit [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (D.l X Y)]

@[reassoc] theorem changeRight_eq (x : H) :
    ((t) x).hom ≫ F.map (d.rightIso v x).hom =
      (D.rightIso v' (F.obj x)).hom ≫ F.obj x ◁ e.hom ≫ μ F x J := by
  simp [changeRight]

@[reassoc] theorem changeRight_natural {x y : H} (f : x ⟶ y) :
    D.R.map (F.map f) ≫ ((t) y).hom = ((t) x).hom ≫ F.map (d.R.map f) := by
  apply (cancel_mono (F.map (d.rightIso v y).hom)).mp
  rw [Category.assoc,changeRight_eq,Category.assoc,← F.map_comp,d.rightIso_natural,
    F.map_comp,changeRight_eq_assoc,D.rightIso_natural_assoc,← whisker_exchange_assoc,μ_natural_left]

@[reassoc] theorem changeRight_tensor (x y : H) :
    D.r (F.obj x) (F.obj y) ≫ D.R.map (μ F x y) ≫ ((t) (x ⊗ y)).hom =
      F.obj x ◁ ((t) y).hom ≫ μ F x (d.R.obj y) ≫ F.map (d.r x y) := by
  apply (cancel_mono (F.map ((d.rightIso v (x ⊗ y)).hom ≫ (α_ x y J).hom))).mp
  simp only [Category.assoc]
  rw [← F.map_comp,d.rightIso_tensor,F.map_comp,changeRight_eq_assoc,D.rightIso_natural_assoc,
    ← μ_natural_right,← whiskerLeft_comp_assoc,changeRight_eq]
  simp only [whiskerLeft_comp,Category.assoc]
  erw [← whisker_exchange_assoc,associativity,associator_naturality_right_assoc,D.rightIso_tensor_assoc]

end Right

@[reassoc] theorem change_balance (x y : H) :
    D.b (F.obj x) (F.obj y) ≫ F.obj x ◁ ((s) y).hom ≫ μ F x (d.L.obj y) =
      ((t) x).hom ▷ F.obj y ≫ μ F (d.R.obj x) y ≫ F.map (d.b x y) := by
  apply (cancel_mono (F.map (x ◁ (d.leftIso v y).hom))).mp
  simp only [Category.assoc]
  rw [← F.map_comp,d.balance_tensor,F.map_comp,← μ_natural_right,← μ_natural_left_assoc,
    ← whiskerLeft_comp_assoc,← comp_whiskerRight_assoc,changeLeft_eq,changeRight_eq]
  simp only [whiskerLeft_comp,comp_whiskerRight,Category.assoc,associativity,
    D.balance_tensor_assoc,associator_naturality_middle_assoc]

end CatLib.TensorReassociation.BalancedMove
