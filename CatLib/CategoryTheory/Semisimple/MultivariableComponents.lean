/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:12:36 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Components on pairs and triples of simple objects

Evaluation at simple representatives is injective for natural transformations
out of functors additive in each variable. No splitting field or abelian
structure on the target is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Preadditive D]
    (k : Type*) [Field k] [Linear k D]
    (sa : ∀ X : A, IsFiniteSemisimple X) (sb : ∀ X : B, IsFiniteSemisimple X)
    (sc : ∀ X : C, IsFiniteSemisimple X)

section Pairs
variable (F G : A ⥤ B ⥤ D)

/-- Evaluate a transformation of bifunctors on simple pairs. -/
def restrict₂ : (F ⟶ G) →ₗ[k] ∀ i : SimpleClass A, ∀ j : SimpleClass B,
    (F.obj i.rep).obj j.rep ⟶ (G.obj i.rep).obj j.rep where
  toFun a i j := (a.app i.rep).app j.rep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include sa sb in
theorem restrict₂_injective [F.Additive] [∀ X, (F.obj X).Additive] :
    Function.Injective (restrict₂ k F G) := by
  intro _ _ h
  exact additive_natTrans_ext sa F G fun i =>
    additive_natTrans_ext sb _ _ (congrFun (congrFun h i))

end Pairs

variable (F G : A ⥤ B ⥤ C ⥤ D)

/-- Evaluate a transformation of trifunctors on simple triples. -/
def restrict₃ : (F ⟶ G) →ₗ[k] ∀ i : SimpleClass A, ∀ j : SimpleClass B, ∀ l : SimpleClass C,
    ((F.obj i.rep).obj j.rep).obj l.rep ⟶ ((G.obj i.rep).obj j.rep).obj l.rep where
  toFun a i j l := ((a.app i.rep).app j.rep).app l.rep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include sa sb sc in
theorem restrict₃_injective [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ X Y, ((F.obj X).obj Y).Additive] : Function.Injective (restrict₃ k F G) := by
  intro _ _ h
  exact additive_natTrans_ext sa F G fun i =>
    restrict₂_injective k sb sc (F.obj i.rep) (G.obj i.rep) (congrFun h i)

end CatLib.Semisimple
