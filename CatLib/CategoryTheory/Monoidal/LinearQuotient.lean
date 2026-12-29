/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Quotient
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.Quotient.Linear

/-! # Additive and linear structure of a tensor quotient

The tensor product descended along a compatible congruence is bilinear.
-/

@[expose] public section
namespace CatLib.TensorStable
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (r : HomRel C) [Congruence r] [TensorStable r]

theorem monoidalPreadditive
    (ha : ∀ ⦃X Y : C⦄ (f g u v : X ⟶ Y), r f g → r u v → r (f+u) (g+v)) :
    letI := Quotient.preadditive r ha
    MonoidalPreadditive (Quotient r) := by
  let := Quotient.preadditive r ha
  exact {
    whiskerLeft_zero {X Y Z} := congrArg (Quotient.functor r).map
      (MonoidalPreadditive.whiskerLeft_zero (X := X.as) (Y := Y.as) (Z := Z.as))
    zero_whiskerRight {X Y Z} := congrArg (Quotient.functor r).map
      (MonoidalPreadditive.zero_whiskerRight (X := X.as) (Y := Y.as) (Z := Z.as))
    whiskerLeft_add := by
      rintro X _ _ ⟨f⟩ ⟨g⟩
      exact congrArg (Quotient.functor r).map (MonoidalPreadditive.whiskerLeft_add (X := X.as) f g)
    add_whiskerRight := by
      rintro X _ _ ⟨f⟩ ⟨g⟩
      exact congrArg (Quotient.functor r).map (MonoidalPreadditive.add_whiskerRight (X := X.as) f g) }

theorem monoidalLinear (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C]
    [Preadditive (Quotient r)] [(Quotient.functor r).Additive]
    [MonoidalPreadditive (Quotient r)]
    (hs : ∀ (a : k) ⦃X Y : C⦄ (f g : X ⟶ Y), r f g → r (a • f) (a • g)) :
    letI := Quotient.linear k r hs
    MonoidalLinear k (Quotient r) := by
  let := Quotient.linear k r hs
  exact {
    whiskerLeft_smul := by
      rintro X _ _ a ⟨f⟩
      exact congrArg (Quotient.functor r).map (MonoidalLinear.whiskerLeft_smul X.as a f)
    smul_whiskerRight := by
      rintro a _ _ ⟨f⟩ X
      exact congrArg (Quotient.functor r).map (MonoidalLinear.smul_whiskerRight a f X.as) }

end CatLib.TensorStable
