/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:15:57 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Resolution
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # The bar terms for an adjunction and its monad

Eilenberg–Moore comparison strictly intertwines the two comonads
after forgetting the proofs of the algebra laws. We keep track of
the comparison at an arbitrary power by an isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] {U : C ⥤ D} {L : D ⥤ C}
  (a : L ⊣ U)

local notation "H" => Monad.comparison a
local notation "G" => U ⋙ L
local notation "T" => Adjunction.toMonad a
local notation "S" => Monad.forget (T) ⋙ Monad.free (T)

/-- Comparison at an arbitrary term of the augmented complex. -/
def comparisonTerm : (n : ℕ) → (X : C) →
    term (S) n ((H).obj X) ≅ (H).obj (term (G) n X)
  | 0, _ => Iso.refl _
  | n+1, X => comparisonTerm n ((G).obj X)

@[reassoc]
theorem comparisonTerm_map (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (power (S) n).map ((H).map f) ≫ (comparisonTerm a n Y).hom =
      (comparisonTerm a n X).hom ≫ (H).map ((power (G) n).map f) := by
  induction n generalizing X Y with
  | zero => exact (comp_id _).trans (id_comp _).symm
  | succ n ih => exact ih ((G).map f)

theorem comparison_counit (X : C) :
    (T).adj.counit.app ((H).obj X) = (H).map (a.counit.app X) := by
  apply Monad.Algebra.Hom.ext
  change (T).map (𝟙 (U.obj X)) ≫ U.map (a.counit.app X) = U.map (a.counit.app X)
  rw [CategoryTheory.Functor.map_id, id_comp]

variable [Preadditive C] [Preadditive D] [U.Additive]

/-- An additive right adjoint makes the induced monad additive. -/
theorem monadAdditive : a.toMonad.toFunctor.Additive where
  map_add {X Y} f g := by
    have e : L.map (f + g) = L.map f + L.map g := by
      apply (a.homEquiv X (L.obj Y)).injective
      have h (t : X ⟶ Y) : a.homEquiv X (L.obj Y) (L.map t) = t ≫ a.unit.app Y := by
        exact (a.unit.naturality t).symm
      rw [h, Adjunction.homEquiv_apply, CategoryTheory.Functor.map_add, Preadditive.comp_add,
        ← Adjunction.homEquiv_apply, ← Adjunction.homEquiv_apply, h, h, Preadditive.add_comp]
    change U.map (L.map _) = U.map (L.map f) + U.map (L.map g)
    rw [e, CategoryTheory.Functor.map_add]

attribute [local instance] monadAdditive

theorem comparisonAdditive : (Monad.comparison a).Additive where
  map_add {_ _} f g := Monad.Algebra.Hom.ext (U.map_add (f := f) (g := g))

attribute [local instance] comparisonAdditive

@[reassoc]
theorem comparisonTerm_d (n : ℕ) (X : C) :
    d (T).adj.counit n ((H).obj X) ≫ (comparisonTerm a n X).hom =
      (comparisonTerm a (n+1) X).hom ≫ (H).map (d a.counit n X) := by
  induction n generalizing X with
  | zero =>
    change (T).adj.counit.app ((H).obj X) ≫ 𝟙 _ = 𝟙 _ ≫ (H).map (a.counit.app X)
    rw [comp_id, id_comp, comparison_counit]
  | succ n ih =>
    rw [d_succ, d_succ a.counit, Preadditive.sub_comp, CategoryTheory.Functor.map_sub,
      Preadditive.comp_sub, comparison_counit]
    apply congrArg₂ (· - ·)
    · exact comparisonTerm_map a (n+1) (a.counit.app X)
    · exact ih ((G).obj X)

end CatLib.Bar
