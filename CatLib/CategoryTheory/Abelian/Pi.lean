/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section
/-! # Products of abelian categories -/

universe w v u v' u'

namespace CategoryTheory.PiAbelian

open Limits

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

instance hasFiniteProducts [∀ i, HasFiniteProducts (C i)] : HasFiniteProducts (∀ i, C i) :=
  ⟨fun n => ⟨fun F => ⟨⟨{
    cone :=
      { pt := fun i => ∏ᶜ fun j : Fin n => F.obj ⟨j⟩ i
        π := Discrete.natTrans fun j i => Pi.π (fun j : Fin n => F.obj ⟨j⟩ i) j.as }
    isLimit :=
      { lift := fun s i => Pi.lift fun j => s.π.app ⟨j⟩ i
        fac := fun _ _ => funext fun _ => Pi.lift_comp_π _ _
        uniq := fun s _ hm => funext fun i => Pi.hom_ext _ _ fun j =>
          (congrFun (hm ⟨j⟩) i).trans (Pi.lift_comp_π (fun j => s.π.app ⟨j⟩ i) j).symm } }⟩⟩⟩⟩

/-- The componentwise preadditive structure on a product of preadditive categories. -/
@[implicit_reducible]
def preadditive [∀ i, Preadditive (C i)] : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

attribute [scoped instance] preadditive

/-- Componentwise scalar action on natural families of morphisms. -/
scoped instance linear (k : Type*) [Semiring k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] :
    Linear k (∀ i, C i) where
  homModule F G := inferInstanceAs (Module k (∀ i, F i ⟶ G i))
  smul_comp _ _ _ c θ η := funext fun i => Linear.smul_comp _ _ _ c (θ i) (η i)
  comp_smul _ _ _ θ c η := funext fun i => Linear.comp_smul _ _ _ (θ i) c (η i)

end CategoryTheory.PiAbelian
