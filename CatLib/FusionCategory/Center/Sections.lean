/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 00:59:50 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Twist
public import CatLib.FusionCategory.Center.Linear

/-! # The braided sections of the forgetful functor from the center

The same fully faithful functor construction applies to the braiding and its
reverse. Its additive and linear structures are inherited on morphisms.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory

namespace CategoryTheory.Center

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

instance : (ofBraided C).Full :=
  CatLib.centerOfBraidedFullyFaithful.full

instance : (ofBraided C).Faithful :=
  CatLib.centerOfBraidedFullyFaithful.faithful

@[simp] theorem ofBraided_obj_β (X U : C) :
    ((ofBraided C).obj X).2.β U = β_ X U := rfl

variable [Preadditive C] [MonoidalPreadditive C]

instance : (ofBraided C).Additive where
  map_add := by intros; rfl

instance (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    (ofBraided C).Linear k where
  map_smul := by intros; rfl

end CategoryTheory.Center

namespace CatLib.FusionCenter

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

/-- The center section associated to the reversed braiding. -/
abbrev reverseBraided : A ⥤ Center A := @Center.ofBraided A _ _ (reverseBraiding A)

end CatLib.FusionCenter
