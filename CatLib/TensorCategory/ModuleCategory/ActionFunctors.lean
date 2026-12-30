/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:38:18 +08:00
-/
module

public import CatLib.TensorCategory.ModuleCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Partial functors of a bilinear module action -/

@[expose] public section
namespace CatLib.TensorCategory.ActionLinear
open CategoryTheory MonoidalCategory MonoidalLeftAction
variable (k : Type*) [Semiring k] {C M : Type*} [Category* C] [Category* M]
  [Preadditive C] [Preadditive M] [Linear k C] [Linear k M] [MonoidalCategory C]
  [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
theorem additive_actionRight (m : M) : (actionRight C m).Additive :=
  ⟨fun {_ _ f g} => add_actionHomLeft (k := k) f g m⟩

theorem linear_actionRight (m : M) : (actionRight C m).Linear k :=
  ⟨fun {_ _} f r => smul_actionHomLeft r f m⟩

include k in
theorem additive_actionLeft (X : C) : (actionLeft M X).Additive :=
  ⟨fun {_ _ f g} => actionHomRight_add (k := k) X f g⟩

theorem linear_actionLeft (X : C) : (actionLeft M X).Linear k :=
  ⟨fun {_ _} f r => actionHomRight_smul r X f⟩

end CatLib.TensorCategory.ActionLinear
