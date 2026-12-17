/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:13:46 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.PermutationPart
public import CatLib.RepresentationTheory.PartitionDiagram.RetractPairing
public import CatLib.CategoryTheory.Linear.TestSummands

/-! # Schur's lemma for the generic partition category

Induct on the length of a row containing an indecomposable summand.
A nonzero map to a shorter row detects a smaller presentation, by the
trace pairing and induction. Otherwise use the permutation part.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {t : k} {X : Row t} {V W : DeligneRep t}

/-- A summand with division endomorphism algebra. -/
def Schur (V : DeligneRep t) := ∀ f : V ⟶ V, f ≠ 0 → IsIso f

theorem iso_out (ht : ∀ n : ℕ, t ≠ (n:k)) (r : Retract V ((rows t).obj X))
    (h : Schur V) (i : Indecomposable W) (f : V ⟶ W) (ne : f ≠ 0) : IsIso f := by
  obtain ⟨g,hg⟩ := pair_from_retract ht r f ne
  have := h _ hg
  exact iso_of_left_inverse i f ne (g ≫ inv (f ≫ g)) (by rw [← Category.assoc, IsIso.hom_inv_id])

theorem iso_in (ht : ∀ n : ℕ, t ≠ (n:k)) (r : Retract V ((rows t).obj X))
    (h : Schur V) (i : Indecomposable W) (f : W ⟶ V) (ne : f ≠ 0) : IsIso f := by
  obtain ⟨g,hg⟩ := pair_to_retract ht r f ne
  have := h _ hg
  exact iso_of_right_inverse i f ne (inv (g ≫ f) ≫ g) (by rw [Category.assoc, IsIso.inv_hom_id])

theorem schur_retract (ht : ∀ n : ℕ, t ≠ (n:k)) (r : Retract V ((rows t).obj X))
    (i : Indecomposable V) : Schur V := by
  induction X using WellFounded.induction (measure (fun A : Row t => Fintype.card A)).wf
      generalizing V with
  | h X ih =>
    by_cases old : ∃ Y : Row t, Fintype.card Y < Fintype.card X ∧ Nonempty (Retract V ((rows t).obj Y))
    · obtain ⟨Y,lt,⟨q⟩⟩ := old
      exact ih Y lt q i
    have fresh : NewAt V X := by
      intro Y lt
      constructor
      · intro f
        by_contra ne
        obtain ⟨U,j,s,nz⟩ := nonzero_on_target k f ne
        have := iso_in ht s (ih Y lt s j) i (f ≫ s.r) nz
        exact old ⟨Y,lt,⟨(asIso (f ≫ s.r)).retract.trans s⟩⟩
      · intro f
        by_contra ne
        obtain ⟨U,j,s,nz⟩ := nonzero_on_source k f ne
        have := iso_out ht s (ih Y lt s j) i (s.i ≫ f) nz
        exact old ⟨Y,lt,⟨(asIso (s.i ≫ f)).symm.retract.trans s⟩⟩
    intro f ne
    obtain ⟨g,e⟩ := regular_new fresh r f
    have p : (f ≫ g) ≫ f ≫ g = f ≫ g := by rw [← Category.assoc, Category.assoc f g f, e]
    rcases idempotent_trivial i _ p with z | one
    · rw [← Category.assoc, z, zero_comp] at e
      exact (ne e.symm).elim
    · exact iso_of_left_inverse i f ne g one

theorem indecomposable_row (ht : ∀ n : ℕ, t ≠ (n:k)) (i : Indecomposable V) :
    ∃ X : Row t, Nonempty (Retract V ((rows t).obj X)) := by
  by_contra! bad
  apply i.1
  rw [IsZero.iff_id_eq_zero]
  apply rows_detect_target
  intro X f
  rw [Category.id_comp]
  by_contra ne
  obtain ⟨U,j,s,nz⟩ := nonzero_on_target k f ne
  have := iso_in ht s (schur_retract ht s j) i _ nz
  exact (bad X).false ((asIso (f ≫ s.r)).retract.trans s)

/-- Any nonzero map between indecomposables is invertible. -/
theorem iso_of_nonzero (ht : ∀ n : ℕ, t ≠ (n:k)) (i : Indecomposable V)
    (j : Indecomposable W) (f : V ⟶ W) (ne : f ≠ 0) : IsIso f := by
  obtain ⟨X,⟨r⟩⟩ := indecomposable_row ht i
  exact iso_out ht r (schur_retract ht r i) j f ne

end CatLib.PartitionDiagram
