/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The pseudofunctor to module categories is linear.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.KLinear
public import CatLib.TensorCategory.Module.SemisimpleCat.Linear
public import CatLib.CategoryTheory.Bicategory.HomModule.Functor

@[expose] public section
/-!
# The pseudofunctor `b ↦ Hom(a, b)` is a linear pseudofunctor

* `CategoryTheory.Bicategory.homModulePseudofunctor_isLinear`
-/

universe w w' v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w', v} B] {a : B} [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w)
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]
  [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]
  (h : ∀ b : B, Linear.IsFiniteSemisimple k (a ⟶ b))

/-- `b ↦ Hom(a, b)` is linear on every category of 1-morphisms, since whiskering is. -/
theorem homModulePseudofunctor_isLinear : (homModulePseudofunctor k h).IsLinear k where
  additive _ _ :=
    ⟨fun {_ _ θ θ'} => RightModuleFunctor.hom_ext <| NatTrans.ext <| funext fun X =>
      CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add X.hom θ θ'⟩
  linear _ _ :=
    { map_smul := fun θ r => RightModuleFunctor.hom_ext <| NatTrans.ext <| funext fun X =>
        CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul X.hom r θ }

end CategoryTheory.Bicategory
