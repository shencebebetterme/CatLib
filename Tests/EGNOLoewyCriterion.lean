/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:39:39 +08:00
-/
import CatLib.TensorCategory.LoewyCriterion

/-! EGNO 4.12.7. Both directions use the given two simple objects. -/

open CatLib CategoryTheory MonoidalCategory
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]

example (test : ∀ X Y : C, Simple X → Simple Y →
    loewyLength k (X ⊗ Y) ≤ loewyLength k X + loewyLength k Y - 1) :
    HasChevalleyProperty (C := C) :=
  (hasChevalleyProperty_iff_loewyLength_simple_tensor_le k).mpr test

example (h : HasChevalleyProperty (C := C)) (X Y : C) [Simple X] [Simple Y] :
    loewyLength k (X ⊗ Y) ≤ 1 :=
  (loewyLength_le_one_iff k _).mpr
    (h.tensor (IsFiniteSemisimple.of_simple X) (IsFiniteSemisimple.of_simple Y))

#print axioms CatLib.loewyLength_le_one_iff
#print axioms CatLib.hasChevalleyProperty_iff_loewyLength_simple_tensor_le
