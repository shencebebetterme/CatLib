/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:04:13 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExteriorTensor

/-! # Coherence for exterior translations -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M : Type*} {N : Type (max (v+1) l)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
local notation "J" => T.tensor.obj
local notation "U" => 𝟙_ C

local notation "R" => act T

theorem natural_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    Functor.whiskerRight ((R).map f) ((R).obj Z) ≫ (mul T Y Z).hom =
      (mul T X Z).hom ≫ (R).map (f ▷ Z) := by
  apply T.hom_ext (rightExactLinear_comp k N (rex T X) (rex T Z)) (rex T _)
  rintro ⟨a,m⟩
  apply (cancel_mono (comp T a (Y ⊗ Z) m).hom).mp
  simp only [NatTrans.comp_app,Functor.whiskerRight_app,Category.assoc,mul_app,
    comp_param,mul_app_assoc]
  rw [← ((R).obj Z).map_comp_assoc,comp_param,((R).obj Z).map_comp,
    Category.assoc,comp_map_assoc]
  simp only [← (J).map_comp]
  congr 3
  ext <;> simp

theorem natural_right (X : C) {Y Z : C} (f : Y ⟶ Z) :
    Functor.whiskerLeft ((R).obj X) ((R).map f) ≫ (mul T X Z).hom =
      (mul T X Y).hom ≫ (R).map (X ◁ f) := by
  apply T.hom_ext (rightExactLinear_comp k N (rex T X) (rex T Y)) (rex T _)
  rintro ⟨a,m⟩
  apply (cancel_mono (comp T a (X ⊗ Z) m).hom).mp
  simp only [NatTrans.comp_app,Functor.whiskerLeft_app,Category.assoc,mul_app,
    comp_param,mul_app_assoc]
  rw [← NatTrans.naturality_assoc,comp_param_assoc]
  simp only [← (J).map_comp]
  congr 3
  ext <;> simp

theorem pentagon (X Y Z : C) :
    Functor.whiskerRight (mul T X Y).hom ((R).obj Z) ≫
      (mul T (X ⊗ Y) Z).hom ≫ (R).map (α_ X Y Z).hom =
    Functor.whiskerLeft ((R).obj X) (mul T Y Z).hom ≫ (mul T X (Y ⊗ Z)).hom := by
  apply T.hom_ext (rightExactLinear_comp k N
    (rightExactLinear_comp k N (rex T X) (rex T Y)) (rex T Z)) (rex T _)
  rintro ⟨a,m⟩
  apply (cancel_mono (comp T a (X ⊗ (Y ⊗ Z)) m).hom).mp
  simp only [NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
    Category.assoc,mul_app,comp_param,mul_app_assoc]
  rw [← ((R).obj Z).map_comp_assoc,mul_app,((R).obj Z).map_comp,((R).obj Z).map_comp,
    Category.assoc,Category.assoc,comp_map_assoc,← NatTrans.naturality_assoc,mul_app_assoc]
  simp only [← (J).map_comp]
  congr 4
  ext <;> simp


theorem left_unit (X : C) :
    Functor.whiskerRight (unit T).hom ((R).obj X) ≫ (mul T (U) X).hom ≫
      (R).map (λ_ X).hom = 𝟙 ((R).obj X) := by
  apply T.hom_ext (rex T X) (rex T X)
  rintro ⟨a,m⟩
  apply (cancel_mono (comp T a X m).hom).mp
  simp only [NatTrans.comp_app,Functor.whiskerRight_app,Category.assoc,comp_param,mul_app_assoc,
    NatTrans.id_app,Category.id_comp]
  rw [← ((R).obj X).map_comp_assoc,unit_app,comp_map_assoc]
  simp only [← (J).map_comp]
  conv_rhs => rw [← Category.comp_id (comp T a X m).hom, ← (J).map_id]
  congr 2
  ext <;> simp

theorem right_unit (X : C) :
    Functor.whiskerLeft ((R).obj X) (unit T).hom ≫ (mul T X (U)).hom ≫
      (R).map (ρ_ X).hom = 𝟙 ((R).obj X) := by
  apply T.hom_ext (rex T X) (rex T X)
  rintro ⟨a,m⟩
  apply (cancel_mono (comp T a X m).hom).mp
  simp only [NatTrans.comp_app,Functor.whiskerLeft_app,Category.assoc,comp_param,mul_app_assoc,
    NatTrans.id_app,Category.id_comp]
  rw [← NatTrans.naturality_assoc,unit_app_assoc]
  simp only [← (J).map_comp]
  conv_rhs => rw [← Category.comp_id (comp T a X m).hom, ← (J).map_id]
  congr 2
  ext <;> simp


end CatLib.RelativeSequence.ExteriorRight
