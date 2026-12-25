/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:59:36 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Quotient


/-! # The coefficient algebra acts on the balanced quotient
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]

variable (M N : ModuleObjects k K C)

def act (a : K) : product M N ⟶ product M N :=
  desc ((M.ρ a).asHom ▷ N.obj ≫ q M N) (fun b => by
    rw [whisker_exchange_assoc, ← balance, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, ← End.mul_asHom, ← End.mul_asHom,
      ← map_mul, ← map_mul, mul_comm])

@[reassoc] theorem q_act (a : K) :
    q M N ≫ act M N a = (M.ρ a).asHom ▷ N.obj ≫ q M N :=
  q_desc _ _

def action : K →ₐ[k] End (product M N) where
  toFun a := .of (act M N a)
  map_one' := by
    apply End.ext
    apply (cancel_epi (q M N)).mp
    change _ ≫ act M N 1 = _ ≫ 𝟙 _
    rw [q_act, map_one, End.one_asHom, id_whiskerRight, id_comp, comp_id]
  map_zero' := by
    apply End.ext
    apply (cancel_epi (q M N)).mp
    change _ ≫ act M N 0 = _ ≫ 0
    rw [q_act, map_zero, End.zero_asHom, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero]
  map_mul' a b := by
    apply End.ext
    apply (cancel_epi (q M N)).mp
    change _ ≫ act M N (a*b) = _ ≫ act M N b ≫ act M N a
    rw [q_act, q_act_assoc, q_act, map_mul, End.mul_asHom, comp_whiskerRight_assoc]
  map_add' a b := by
    apply End.ext
    apply (cancel_epi (q M N)).mp
    change _ ≫ act M N (a+b) = _ ≫ (act M N a + act M N b)
    rw [q_act, Preadditive.comp_add, q_act, q_act, map_add, End.add_asHom,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
  commutes' r := by
    apply End.ext
    apply (cancel_epi (q M N)).mp
    change _ ≫ act M N (algebraMap k K r) = _ ≫ (r • 𝟙 _)
    rw [q_act, Algebra.algebraMap_eq_smul_one, map_smul, map_one, End.smul_asHom,
      End.one_asHom, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      id_comp, Linear.comp_smul, comp_id]

/-- Tensor product over K. -/
abbrev tensor : ModuleObjects k K C := ⟨product M N, action M N⟩

@[reassoc] theorem q_action (a : K) :
    q M N ≫ ((tensor M N).ρ a).asHom = (M.ρ a).asHom ▷ N.obj ≫ q M N :=
  q_act M N a

@[reassoc] theorem q_action' (a : K) :
    q M N ≫ ((tensor M N).ρ a).asHom = M.obj ◁ (N.ρ a).asHom ≫ q M N :=
  (q_action M N a).trans (balance M N a)

end CatLib.ModuleObjects.Balanced
