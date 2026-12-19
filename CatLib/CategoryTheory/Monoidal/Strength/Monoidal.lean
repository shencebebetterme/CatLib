/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:23:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Strength.Basic

/-! # The monoidal monad of two commuting strengths -/

@[expose] public section
noncomputable section
namespace CatLib.CommutingStrengths
open CategoryTheory Category MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C}
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

open MonadExtension
variable (s : CommutingStrengths T) (X Y Z : C)

theorem natural_l {X Y : C} (f : X ⟶ Y) :
    T.map f ▷ T.obj Z ≫ s.tensor Y Z = s.tensor X Z ≫ T.map (f ▷ Z) := by
  unfold tensor
  rw [s.l₁_assoc,pre,s.r₁,assoc,post]

theorem natural_r {Y Z : C} (f : Y ⟶ Z) :
    T.obj X ◁ T.map f ≫ s.tensor X Z = s.tensor X Y ≫ T.map (X ◁ f) := by
  unfold tensor
  rw [s.l₂_assoc,pre,s.r₂,assoc,post]

theorem act_l :
    T.μ.app X ▷ T.obj Y ≫ s.tensor X Y =
      s.r (T.obj X) (T.obj Y) ≫ lift T (s.tensor X Y) := by
  rw [s.alt,s.rm_assoc,MonadExtension.comp]

theorem act_r :
    T.obj X ◁ T.μ.app Y ≫ s.tensor X Y =
      s.l (T.obj X) (T.obj Y) ≫ lift T (s.tensor X Y) := by
  unfold tensor
  rw [s.lm_assoc,MonadExtension.comp]

theorem mul :
    s.tensor (T.obj X) (T.obj Y) ≫ T.map (s.tensor X Y) ≫ T.μ.app (X ⊗ Y) =
      (T.μ.app X ⊗ₘ T.μ.app Y) ≫ s.tensor X Y := by
  rw [MonoidalCategory.tensorHom_def,assoc,s.act_r]
  erw [s.l₁_assoc,pre]
  rw [s.act_l,← MonadExtension.comp,tensor.eq_def s (T.obj X) (T.obj Y),assoc]
  rfl

@[reassoc] theorem bind_r {U V : C} (f : U ⟶ T.obj V) :
    (lift T f ▷ Z) ≫ s.r V Z = s.r U Z ≫ lift T ((f ▷ Z) ≫ s.r V Z) := by
  rw [lift,comp_whiskerRight,assoc,s.rm,s.r₁_assoc,pre]

theorem wide :
    (s.tensor X Y ▷ Z) ≫ s.r (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom =
      (α_ (T.obj X) (T.obj Y) Z).hom ≫ (T.obj X ◁ s.r Y Z) ≫ s.tensor X (Y ⊗ Z) := by
  unfold tensor
  rw [comp_whiskerRight,assoc,s.bind_r_assoc,post,assoc (s.r X Y ▷ Z),s.rr,
    ← pre,s.lr_assoc]

theorem tensor_assoc :
    (s.tensor X Y ▷ T.obj Z) ≫ s.tensor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom =
      (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫ T.obj X ◁ s.tensor Y Z ≫ s.tensor X (Y ⊗ Z) := by
  rw [tensor.eq_def s (X ⊗ Y) Z,assoc,s.l₁_assoc,post,pre,s.wide,← pre,s.ll_assoc,
    tensor.eq_def s Y Z,whiskerLeft_comp,assoc,lift.eq_def T (s.r Y Z),whiskerLeft_comp,
    assoc,s.act_r,s.l₂_assoc,pre]

/-- The tensorator is the common value of the two iterated strengths. -/
@[instance_reducible] def monoidal : IsMonoidalMonad T where
  ε := T.η.app _
  μ := s.tensor
  μ_natural_left f Z := s.natural_l Z f
  μ_natural_right X f := s.natural_r X f
  associativity := s.tensor_assoc
  left_unitality X := by rw [s.from_left_assoc,s.left]
  right_unitality X := by rw [s.from_right_assoc,s.right]
  one := rfl
  unit_tensor X Y := by rw [tensorHom_def,assoc,s.from_right]; exact s.ru X Y
  mul_one := by erw [T.right_unit,comp_id]
  mul_tensor := s.mul

end CatLib.CommutingStrengths
