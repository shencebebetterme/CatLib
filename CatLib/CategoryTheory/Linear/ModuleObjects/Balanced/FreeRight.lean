/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:03:09 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.FreeLeft


/-! # The balanced product with a free second input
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

variable (M : ModuleObjects k K C) (X : C)

def rightAction : M.obj ⊗ (p k K).obj X ⟶ M.obj ⊗ X :=
  (p k K).mapDesc (tensorLeft M.obj) (X := X)
    (((tensorRight X).mapLinearMap k).comp
      ((End.linearEquiv (R := k)).toLinearMap.comp M.ρ.toLinearMap))

@[reassoc] theorem rightAction_fac (a : K) :
    M.obj ◁ (p k K).ι X a ≫ rightAction M X = (M.ρ a).asHom ▷ X := by
  unfold rightAction
  erw [(p k K).map_ι_desc (tensorLeft M.obj) (X := X)]
  rfl

def rightReduce : (tensor M (free X)).obj ⟶ M.obj ⊗ X :=
  desc (M := M) (N := free X) (rightAction M X) (by
    intro a
    apply (p k K).map_ext (tensorLeft M.obj) (X := X)
    intro b
    change M.obj ◁ (p k K).ι X b ≫ _ ≫ _ =
      M.obj ◁ (p k K).ι X b ≫ M.obj ◁ (p k K).left X a ≫ _
    rw [← whiskerLeft_comp_assoc, DualFamily.ι_left, rightAction_fac, whisker_exchange_assoc,
      rightAction_fac, ← comp_whiskerRight, ← End.mul_asHom, ← map_mul, mul_comm])

@[reassoc] theorem q_rightReduce :
    q M (free X) ≫ rightReduce M X = rightAction M X := by
  rw [rightReduce, q_desc]

def rightGen : M.obj ⊗ X ⟶ (tensor M (free X)).obj :=
  M.obj ◁ gen k K X ≫ q M (free X)

@[reassoc] theorem ι_right (a : K) :
    M.obj ◁ (p k K).ι X a ≫ q M (free X) = (M.ρ a).asHom ▷ X ≫ rightGen M X := by
  rw [rightGen, ← whisker_exchange_assoc, balance M (free X), ← whiskerLeft_comp_assoc, gen_act]

@[reassoc] theorem rightGen_action (a : K) :
    rightGen M X ≫ ((tensor M (free X)).ρ a).asHom = (M.ρ a).asHom ▷ X ≫ rightGen M X := by
  rw [rightGen, assoc, q_action, whisker_exchange_assoc]

def freeRight : M.obj ⊗ X ≅ (tensor M (free X)).obj where
  hom := rightGen M X
  inv := rightReduce M X
  hom_inv_id := by
    rw [rightGen, assoc, q_rightReduce, gen, rightAction_fac, map_one,
      End.one_asHom, id_whiskerRight]
  inv_hom_id := by
    apply (cancel_epi (q M (free X))).mp
    apply (p k K).map_ext (tensorLeft M.obj) (X := X)
    intro a
    change M.obj ◁ (p k K).ι X a ≫ _ = M.obj ◁ (p k K).ι X a ≫ _
    rw [q_rightReduce_assoc, rightAction_fac_assoc, comp_id, ι_right]

end CatLib.ModuleObjects.Balanced
