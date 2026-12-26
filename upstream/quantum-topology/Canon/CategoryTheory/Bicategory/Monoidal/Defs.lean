/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

variable (B) in
structure OneCellPredicate where
  mem : ∀ {a b : B}, (a ⟶ b) → Prop
  id_mem (a : B) : mem (𝟙 a)
  comp_mem {a b c : B} {f : a ⟶ b} {g : b ⟶ c} : mem f → mem g → mem (f ≫ g)

variable (B) in
def adjointChainClass : OneCellPredicate B where
  mem {a b} f := ∃ (s : ℤ → (a ⟶ b)) (t : ℤ → (b ⟶ a)), s 0 = f ∧
    ∀ n, Nonempty (t n ⊣ s n) ∧ Nonempty (s n ⊣ t (n + 1))
  id_mem a := ⟨fun _ => 𝟙 a, fun _ => 𝟙 a, rfl, fun _ => ⟨⟨Adjunction.id a⟩, ⟨Adjunction.id a⟩⟩⟩
  comp_mem := by
    rintro _ _ _ _ _ ⟨s, t, rfl, h⟩ ⟨s', t', rfl, h'⟩
    exact ⟨fun n => s n ≫ s' n, fun n => t' n ≫ t n, rfl, fun n =>
      ⟨⟨(h' n).1.some.comp (h n).1.some⟩, ⟨(h n).2.some.comp (h' n).2.some⟩⟩⟩

end CategoryTheory.Bicategory
