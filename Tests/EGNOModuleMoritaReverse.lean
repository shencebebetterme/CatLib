/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:14:53 +08:00
-/
import CatLib.TensorCategory.Module.MoritaReverse

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction CatLib

#check MoritaDualEquivalence.ofReverse
#print axioms MoritaDualEquivalence.ofReverse

variable (k : Type*) [Field k]
    {C D M : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
    (t : D ≌ (DualModuleCategory C M k)ᴹᵒᵖ) [t.functor.Monoidal] [t.functor.Linear k]

example {X Y : D} (f : X ⟶ Y) (m : M) :
    ((MoritaDualEquivalence.ofReverse k t).equiv.functor.map f.mop).unmop.hom.hom.app m =
      (t.functor.map f).unmop.unmop.hom.hom.app m := rfl
