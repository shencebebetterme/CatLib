/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassDuality
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
open CatLib
/-! # Sums over the classes of simple objects, on a system of representatives -/

namespace CatLib
open TensorCategory

open CategoryTheory CategoryTheory.Limits

universe v u

namespace SimpleClass

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A family of simple objects, pairwise non-isomorphic and containing an isomorphic copy of
every simple object, is in bijection with the isomorphism classes of simple objects. -/
noncomputable def equivOfComplete {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) : ι ≃ SimpleClass C :=
  Equiv.ofBijective (fun i => of (S i))
    ⟨fun i j h => hinj i j ((of_eq_iff).1 h), fun a => by
      obtain ⟨i, ⟨e⟩⟩ := hsurj a.rep inferInstance
      exact ⟨i, by rw [← of_rep a]; exact ((of_eq_iff).2 ⟨e⟩).symm⟩⟩

/-- A sum over the classes of simple objects is the sum, over a finite system of
representatives, of the values at the classes of the representatives. -/
theorem finsum_eq_sum_of_complete {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (f : SimpleClass C → M) :
    ∑ᶠ a : SimpleClass C, f a = ∑ i, f (of (S i)) := by
  rw [← finsum_comp_equiv (equivOfComplete S hinj hsurj), finsum_eq_sum_of_fintype]
  rfl

end SimpleClass

end CatLib
