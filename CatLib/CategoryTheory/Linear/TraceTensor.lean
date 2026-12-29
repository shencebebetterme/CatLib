/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:49 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TraceDescent
public import CatLib.CategoryTheory.Monoidal.LinearQuotient

/-! # Monoidal structure of a linear trace quotient

It is enough to check stability under whiskering on the radical.
The descended tensor product is additive and linear on both sides.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Linear
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)

/-- Tensor-ideal criterion using zero classes only. -/
theorem CyclicTrace.tensorStable_of_radical
    (left : ∀ (X : C) {Y Z : C} {f : Y ⟶ Z}, f ∈ t.radical Y Z →
      X ◁ f ∈ t.radical (X ⊗ Y) (X ⊗ Z))
    (right : ∀ {Y Z : C} {f : Y ⟶ Z} (X : C), f ∈ t.radical Y Z →
      f ▷ X ∈ t.radical (Y ⊗ X) (Z ⊗ X)) :
    TensorStable t.relation where
  left := by
    intro X Y Z f g h
    rw [t.relation_iff_sub, ← show X ◁ (f - g) = X ◁ f - X ◁ g from (tensorLeft X).map_sub]
    exact left X ((t.relation_iff_sub f g).mp h)
  right := by
    intro Y Z f g X h
    rw [t.relation_iff_sub, ← show (f - g) ▷ X = f ▷ X - g ▷ X from (tensorRight X).map_sub]
    exact right X ((t.relation_iff_sub f g).mp h)

variable [TensorStable t.relation]

instance CyclicTrace.monoidalPreadditive : MonoidalPreadditive t.Quot :=
  TensorStable.monoidalPreadditive t.relation (fun _ _ => t.add_rel)

instance CyclicTrace.monoidalLinear [MonoidalLinear k C] : MonoidalLinear k t.Quot :=
  TensorStable.monoidalLinear t.relation k (fun a _ _ => t.smul_rel a)

end Linear

end CatLib
