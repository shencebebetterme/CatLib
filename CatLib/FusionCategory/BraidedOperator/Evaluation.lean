/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:23:04 +08:00
-/
module

public import CatLib.FusionCategory.BraidedOperator.Slide

/-! # Evaluation of operators with coefficients in an algebra -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedOperator
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

open RestrictedTensor
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {X Y Z A B M N : C} [MonObj A] [MonObj B]

structure Action (A : C) [MonObj A] (N : C) where
  act : A ⊗ N ⟶ N
  one : η[A] ▷ N ≫ act = (λ_ N).hom
  mul : μ[A] ▷ N ≫ act = (α_ A A N).hom ≫ A ◁ act ≫ act

def regular (A : C) [MonObj A] : Action A A where
  act := μ[A]
  one := MonObj.one_mul _
  mul := MonObj.mul_assoc _

def taut (N : C) : Action (matrixAlgebra N).X N where
  act := ev N
  one := ModuleInternalHom.identity_eval (ModuleInternalHom.regular N N)
  mul := eval_mul N

def Action.restrict (u : Action B N) (j : A ⟶ B) [IsMonHom j] : Action A N where
  act := j ▷ N ≫ u.act
  one := by rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, u.one]
  mul := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight, Category.assoc,
      u.mul, ← tensorHom_id (j ⊗ₘ j), associator_naturality_assoc, tensorHom_id,
      tensorHom_def', Category.assoc, ← whisker_exchange_assoc, whiskerLeft_comp, Category.assoc]

def ins (f : X ⟶ Y ⊗ A) (N : C) := f ▷ N ≫ (α_ Y A N).hom

def evaluate (u : Action A N) : (X ⟶ Y ⊗ A) →ₗ[ℂ] (X ⊗ N ⟶ Y ⊗ N) where
  toFun f := ins f N ≫ Y ◁ u.act
  map_add' := by intros; simp [ins, Preadditive.add_comp]
  map_smul' := by intros; simp [ins, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

theorem evaluate_eq (u : Action A N) (f : X ⟶ Y ⊗ A) :
    evaluate u f = ins f N ≫ Y ◁ u.act := rfl

def constant (A : C) [MonObj A] (f : X ⟶ Y) := f ≫ (ρ_ Y).inv ≫ Y ◁ η[A]

def compose (f : X ⟶ Y ⊗ A) (g : Y ⟶ Z ⊗ A) := f ≫ ins g A ≫ Z ◁ μ[A]

theorem eval_constant (u : Action A N) (f : X ⟶ Y) :
    evaluate u (constant A f) = f ▷ N := by
  rw [evaluate_eq, constant, ins, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp, u.one]
  monoidal

theorem eval_compose (u : Action A N) (f : X ⟶ Y ⊗ A) (g : Y ⟶ Z ⊗ A) :
    evaluate u (compose f g) = evaluate u f ≫ evaluate u g := by
  simp only [evaluate_eq, compose, ins, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, u.mul, whisker_exchange_assoc g u.act]
  monoidal

theorem eval_bend (u : Action A N) (f : X ⟶ Y ⊗ A) :
    bend X N Y N (evaluate u f) =
      (tensorLeftHomEquiv X Y (Yᘁ) A).symm f ▷ N ≫ u.act := by
  rw [evaluate_eq, ins, Category.assoc, ← tensorHom_id, ← id_tensorHom, bend_contract]

theorem eval_injective (j : A ⟶ (matrixAlgebra N).X) [IsMonHom j] [Mono j] :
    Function.Injective (evaluate (X := X) (Y := Y) ((taut N).restrict j)) := by
  intro f g e
  have w := congrArg (bend X N Y N) e
  rw [eval_bend, eval_bend] at w
  apply (tensorLeftHomEquiv X Y (Yᘁ) A).symm.injective
  apply (cancel_mono j).mp
  apply (ModuleInternalHom.regular N N).homEquiv.injective
  rw [eval_hom, eval_hom, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  exact w

theorem eval_entry_of_factor (j : A ⟶ (matrixAlgebra N).X) [IsMonHom j]
    (t : X ⊗ N ⟶ X ⊗ N) (a : Xᘁ ⊗ X ⟶ A) (e : a ≫ j = entry t) :
    evaluate ((taut N).restrict j) (tensorLeftHomEquiv X X (Xᘁ) A a) = t := by
  apply (bend X N X N).injective
  rw [eval_bend, Equiv.symm_apply_apply, ← eval_entry, ← e, comp_whiskerRight, Category.assoc]
  rfl


theorem eval_reduce (q : A ⟶ B) [IsMonHom q] (f : X ⟶ Y ⊗ A)
    (g : X ⟶ Y) (h : f ≫ Y ◁ q = constant B g) :
    evaluate ((regular B).restrict q) f = g ▷ B := by
  rw [← eval_constant (regular B) g, ← h, evaluate_eq, evaluate_eq, ins, ins,
    comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp]
  rfl

end CatLib.BraidedOperator
