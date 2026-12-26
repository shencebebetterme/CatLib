/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.SimpleClassSum.
-/
module
public import Canon.Lemmas.TensorCat.SimpleClass.Additional
public import Canon.Lemmas.TensorCat.SimpleClassSum

@[expose] public section
/-! # Sums over the classes of simple objects, on a system of representatives -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

namespace SimpleClass

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The number of classes of simple objects is the size of a system of representatives. -/
theorem card_eq_of_complete {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    Nat.card (SimpleClass C) = Nat.card ι :=
  (Nat.card_congr (equivOfComplete S hinj hsurj)).symm

/-- A sum over the classes of simple objects of a function of the chosen representative that
takes equal values on isomorphic simple objects is the sum of its values on a finite system
of representatives. -/
theorem finsum_out_eq_sum_of_complete {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (g : C → M)
    (hg : ∀ X Y : C, Simple X → Simple Y → Nonempty (X ≅ Y) → g X = g Y) :
    ∑ᶠ a : SimpleClass C, g a.out = ∑ i, g (S i) := by
  rw [finsum_eq_sum_of_complete S hinj hsurj]
  exact Finset.sum_congr rfl fun i _ =>
    hg _ _ inferInstance inferInstance (nonempty_out_mk_iso (S i))

end SimpleClass

end TensorCat
