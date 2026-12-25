/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:02:25 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Map
public import CatLib.CategoryTheory.Linear.ModuleObjects.MapCopower


/-! # The balanced product with a free first input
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

variable (X : C) (M : ModuleObjects k K C)

/-- Tensor the free generator with a module. -/
abbrev free (X : C) : ModuleObjects k K C := ⟨(p k K).obj X, (p k K).representation X⟩

def gen (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] [Linear k C]
    [Module.Finite k K] [Module.Projective k K] (X : C) :
    X ⟶ (free (k := k) (K := K) X).obj := (p k K).ι X 1

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
@[reassoc] theorem gen_act (a : K) :
    gen k K X ≫ ((free X).ρ a).asHom = (p k K).ι X a := by
  change (p k K).ι X 1 ≫ (p k K).left X a = _
  rw [DualFamily.ι_left, mul_one]

def leftAction : (p k K).obj X ⊗ M.obj ⟶ X ⊗ M.obj :=
  (p k K).mapDesc (tensorRight M.obj) (X := X)
    (((tensorLeft X).mapLinearMap k).comp
      ((End.linearEquiv (R := k)).toLinearMap.comp M.ρ.toLinearMap))

@[reassoc] theorem leftAction_fac (a : K) :
    (p k K).ι X a ▷ M.obj ≫ leftAction X M = X ◁ (M.ρ a).asHom := by
  unfold leftAction
  erw [(p k K).map_ι_desc (tensorRight M.obj) (X := X)]
  rfl

def leftReduce : (tensor (free X) M).obj ⟶ X ⊗ M.obj :=
  desc (M := free X) (N := M) (leftAction X M) (by
    intro a
    apply (p k K).map_ext (tensorRight M.obj) (X := X)
    intro b
    change (p k K).ι X b ▷ M.obj ≫ (p k K).left X a ▷ M.obj ≫ _ =
      (p k K).ι X b ▷ M.obj ≫ _ ≫ _
    rw [← comp_whiskerRight_assoc, DualFamily.ι_left, leftAction_fac, ← whisker_exchange_assoc,
      leftAction_fac, ← whiskerLeft_comp, ← End.mul_asHom, ← map_mul, mul_comm])

@[reassoc] theorem q_leftReduce :
    q (free X) M ≫ leftReduce X M = leftAction X M := by
  rw [leftReduce, q_desc]

def leftGen : X ⊗ M.obj ⟶ (tensor (free X) M).obj :=
  gen k K X ▷ M.obj ≫ q (free X) M

@[reassoc] theorem ι_left (a : K) :
    (p k K).ι X a ▷ M.obj ≫ q (free X) M = X ◁ (M.ρ a).asHom ≫ leftGen X M := by
  rw [leftGen, whisker_exchange_assoc, ← balance (free X) M, ← comp_whiskerRight_assoc, gen_act]

@[reassoc] theorem leftGen_action (a : K) :
    leftGen X M ≫ ((tensor (free X) M).ρ a).asHom = X ◁ (M.ρ a).asHom ≫ leftGen X M := by
  rw [leftGen, assoc, q_action', whisker_exchange_assoc]

def freeLeft : X ⊗ M.obj ≅ (tensor (free X) M).obj where
  hom := leftGen X M
  inv := leftReduce X M
  hom_inv_id := by
    rw [leftGen, assoc, q_leftReduce, gen, leftAction_fac, map_one,
      End.one_asHom, whiskerLeft_id]
  inv_hom_id := by
    apply (cancel_epi (q (free X) M)).mp
    apply (p k K).map_ext (tensorRight M.obj) (X := X)
    intro a
    change (p k K).ι X a ▷ M.obj ≫ _ = (p k K).ι X a ▷ M.obj ≫ _
    rw [q_leftReduce_assoc, leftAction_fac_assoc, comp_id, ι_left]

end CatLib.ModuleObjects.Balanced
