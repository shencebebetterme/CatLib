/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:34:14 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Whiskering

/-! # Linear whiskering of natural transformations -/

@[expose] public section
noncomputable section
namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {k : Type*} [Semiring k]

theorem whiskerLeft_zero [Limits.HasZeroMorphisms E] (F : C ⥤ D) {H K : D ⥤ E} :
    whiskerLeft F (0 : H ⟶ K) = 0 := rfl

variable [Preadditive E]

theorem whiskerLeft_add (F : C ⥤ D) {H K : D ⥤ E} (u v : H ⟶ K) :
    whiskerLeft F (u + v) = whiskerLeft F u + whiskerLeft F v := rfl

theorem whiskerLeft_smul [CategoryTheory.Linear k E] (F : C ⥤ D) {H K : D ⥤ E} (r : k) (u : H ⟶ K) :
    whiskerLeft F (r • u) = r • whiskerLeft F u := rfl

variable [Preadditive D]

theorem whiskerRight_add {F G : C ⥤ D} (u v : F ⟶ G) (H : D ⥤ E) [H.Additive] :
    whiskerRight (u + v) H = whiskerRight u H + whiskerRight v H := by
  ext X
  exact H.map_add

theorem whiskerRight_smul [CategoryTheory.Linear k D] [CategoryTheory.Linear k E] {F G : C ⥤ D}
    (r : k) (u : F ⟶ G) (H : D ⥤ E) [H.Linear k] :
    whiskerRight (r • u) H = r • whiskerRight u H := by
  ext X
  exact H.map_smul r (u.app X)

end CategoryTheory.Functor
