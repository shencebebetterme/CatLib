/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:09:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.StackCompatibility

/-! # The bimonad structure on a centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C} (P : Centralizer T.toFunctor)
local notation "F" => T.toFunctor
local notation "Z₀" => fun X => Universal.obj (P X)
variable [IsBimonad T]

theorem unit_desc {X U : C} (p : Pass T X U) :
    P.unit X ≫ (P X).desc p = close p := by
  rw [unit,assoc,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    Universal.fac_assoc]
  rfl

theorem unit_delta (X Y : C) :
    P.unit (X ⊗ Y) ≫ P.delta X Y = P.unit X ⊗ₘ P.unit Y :=
  (P.unit_desc _).trans (close_stack _ _)

theorem unit_counit : P.unit (𝟙_ C) ≫ P.counit = 𝟙 _ :=
  (P.unit_desc _).trans close_empty

variable [RightRigidCategory C]

theorem part_binary (X : C) : Binary (T := T) (P X).part (P.freeFamily X) := by
  intro A B
  unfold vertical
  apply (cancel_epi (α_ X A B).hom).mp
  apply (cancel_mono (α_ (T.obj A) (T.obj B) ((Z₀) X)).hom).mp
  simp only [assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,comp_id,freeFamily]
  exact (P.cross X A B).symm

theorem desc_binary {X U : C} (p : Pass T X U) (q : Pass T U U) (h : Binary p q) :
    P.mul X ≫ (P X).desc p = P.map ((P X).desc p) ≫ (P U).desc q := by
  apply (P _).hom_ext
  intro B
  rw [whiskerLeft_comp,whiskerLeft_comp,P.mul_spec_assoc,P.natural_assoc,Universal.fac]
  apply P.tensor_ext X
  intro A
  rw [whiskerLeft_comp,whiskerLeft_comp,P.cross_assoc,split,assoc,
    ← associator_naturality_right,← whisker_exchange_assoc,Universal.fac_assoc,
    ← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,Universal.fac]
  have w := h A B
  unfold vertical at w
  erw [← assoc (p.app _),w]
  simp

theorem mul_delta (X Y : C) :
    P.mul (X ⊗ Y) ≫ P.delta X Y = P.map (P.delta X Y) ≫
      P.delta ((Z₀) X) ((Z₀) Y) ≫ (P.mul X ⊗ₘ P.mul Y) := by
  have e : (P ((Z₀) X ⊗ (Z₀) Y)).desc (stack (T := T) (P.freeFamily X) (P.freeFamily Y)) =
      P.delta ((Z₀) X) ((Z₀) Y) ≫ (P.mul X ⊗ₘ P.mul Y) := by
    apply (P _).hom_ext
    intro A
    erw [Universal.fac,whiskerLeft_comp,P.delta_post]
    have t (R : C) : (P ((Z₀) R)).part.post (P.mul R) = P.freeFamily R :=
      NatTrans.ext (funext (P.mul_spec R))
    rw [t,t]
  rw [← e]
  exact P.desc_binary _ _ (stack_binary (P.part_binary X) (P.part_binary Y))

theorem mul_counit : P.mul (𝟙_ C) ≫ P.counit = P.map P.counit ≫ P.counit :=
  P.desc_binary _ _ empty_binary

@[instance_reducible]
def bimonad : IsBimonad P.oplaxMonad where
  toOplaxMonoidal := P.comonoidal
  unit_one := P.unit_counit
  unit_tensor := P.unit_delta
  mul_one := P.mul_counit
  mul_tensor := P.mul_delta

end Centralizer
end CatLib.HopfDouble
