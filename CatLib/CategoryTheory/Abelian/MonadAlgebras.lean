/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:19:09 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ConservativeFunctor
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite

/-! # Algebras for additive right-exact monads

The Eilenberg–Moore category of an additive monad is preadditive. When the
base is abelian and the monad preserves finite colimits, the forgetful
functor creates finite limits and colimits and detects abelianness.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadAlgebras
open CategoryTheory Limits

variable {C : Type*} [Category* C] (T : Monad C)

section
variable [Preadditive C] [(T : C ⥤ C).Additive]

/-- Morphisms of monad algebras form an additive subgroup of the base hom group. -/
def homSubgroup (P Q : T.Algebra) : AddSubgroup (P.A ⟶ Q.A) where
  carrier := { f | T.map f ≫ Q.a = P.a ≫ f }
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change T.map (f + g) ≫ _ = _
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  neg_mem' {f} hf := by
    change T.map (-f) ≫ _ = _
    rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, hf]

/-- The underlying map identifies algebra maps with the intertwining subgroup. -/
def homEquiv (P Q : T.Algebra) : (P ⟶ Q) ≃ homSubgroup T P Q where
  toFun f := ⟨f.f, f.h⟩
  invFun f := ⟨f.1, f.2⟩

instance : Preadditive T.Algebra where
  homGroup P Q := (homEquiv T P Q).addCommGroup
  add_comp _ _ _ f g h := Monad.Algebra.Hom.ext (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := Monad.Algebra.Hom.ext (Preadditive.comp_add _ _ _ f.f g.f h.f)

instance : T.forget.Additive where map_add := by intros; rfl
end

variable [Abelian C] [(T : C ⥤ C).Additive] [PreservesFiniteColimits (T : C ⥤ C)]

instance : CreatesFiniteColimits T.forget where
  createsFiniteColimits _ _ _ := inferInstance

/-- An additive right-exact monad on an abelian category has an abelian
category of algebras, with the pointwise additive structure on morphisms. -/
instance abelian : Abelian T.Algebra := by
  letI := hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits T.forget
  letI := hasFiniteColimits_of_hasColimits_of_createsFiniteColimits T.forget
  exact CatLib.abelianOfConservativeFunctor T.forget

end CatLib.MonadAlgebras
