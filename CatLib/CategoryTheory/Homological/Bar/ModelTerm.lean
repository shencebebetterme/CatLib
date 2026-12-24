/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:25:22 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Equivalent
public import CatLib.CategoryTheory.Homological.Bar.Reduction

/-! # Bar resolutions in a concrete category of monad modules

Transport the resolution along an equivalence over the base, keeping
the original monad multiplication and the coefficient action visible.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {D C : Type*} [Category.{v} D] [Category.{v} C] (T : Monad D)

/-- The free-forgetful adjunction with definitionally the original unit
and action as unit and counit. -/
def algebraAdjunction : T.free ⊣ T.forget where
  unit := { app := T.η.app, naturality := T.η.naturality }
  counit := {
    app X := ⟨X.a, X.assoc.symm⟩
    naturality _ _ f := Monad.Algebra.Hom.ext f.h }
  left_triangle_components X := Monad.Algebra.Hom.ext (T.right_unit X)
  right_triangle_components X := X.unit

variable (e : C ≌ T.Algebra) {L : D ⥤ C} (a : L ⊣ e.functor ⋙ T.forget)
local notation "U" => (CategoryTheory.Equivalence.functor e ⋙ T.forget)
local notation "B" => (U) ⋙ L
local notation "F" => CategoryTheory.Equivalence.functor e
local notation "Y" => fun X => CategoryTheory.Functor.obj (F) X
local notation "P" => fun X => MonadBar.term T (Monad.Algebra.A (Y X))
local notation "Q" => equivalent a (algebraAdjunction T) e (Iso.refl _)

/-- In positive degrees the bar terms are free algebras on monad powers. -/
def modelFree (X : C) (n : ℕ) :
    T.free.obj (P X n) ≅ (F).obj (term (B) (n+1) X) :=
  reducedFree (algebraAdjunction T) (Y X) n ≪≫ (Q).iterate (n+1) X

/-- The powers in the base category after forgetting the action. -/
def modelTerm (X : C) (n : ℕ) :
    P X n ≅ (U).obj (term (B) n X) :=
  reducedTerm (algebraAdjunction T) (Y X) n ≪≫ T.forget.mapIso ((Q).iterate n X)

theorem modelTerm_succ (X : C) (n : ℕ) :
    (modelTerm T e a X (n+1)).hom = (modelFree T e a X n).hom.f := rfl

variable [Preadditive C] [Preadditive D] [T.toFunctor.Additive] [e.functor.Additive]

theorem modelTerm_d (X : C) (n : ℕ) :
    (modelTerm T e a X (n+1)).hom ≫ (U).map (d a.counit n X) =
      (-1 : ℤ)^n • (MonadBar.tail T (Y X) n ≫ (modelTerm T e a X n).hom) := by
  let b := algebraAdjunction T
  let M := (Y X)
  change ((reducedTerm b M (n+1)).hom ≫ T.forget.map ((Q).iterate (n+1) X).hom) ≫
      T.forget.map ((F).map (d a.counit n X)) = _
  rw [assoc, ← T.forget.map_comp, Interchange.differential, T.forget.map_comp, ← assoc,
    reducedTerm_d, Preadditive.zsmul_comp, assoc]
  rfl

end CatLib.Bar
