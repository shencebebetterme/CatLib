/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:17:35 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.TracePairing
public import CatLib.RepresentationTheory.OrientedBrauer.ShuffleRegular
public import CatLib.RepresentationTheory.OrientedBrauer.ProbeGrowth
public import CatLib.CategoryTheory.Linear.TestSummands
public import CatLib.CategoryTheory.Linear.SemisimpleCriterion
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Reduction of Schur's lemma to the top part of the Brauer algebra

For an indecomposable summand choose a shortest tensor word containing it.
A nonzero morphism to or from a shorter word would detect a shorter
presentation, by the nondegenerate trace pairing and induction. Thus the
endomorphism algebra only needs inner inverses on the new summands.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {t : k} {σ : Option k} {V W : Completed t σ}
local notation "I" => inclusion (Word t σ)
local notation "C" => Completed t σ
local notation "w" => word t σ

theorem unit_scalars (t : k) (s : Standard σ) :
    Function.Bijective (algebraMap k (End (𝟙_ (Completed t σ)))) := by
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
  exact End.linearEquiv.finrank_eq.trans
    ((inclusionEquiv (𝟙_ (Word t σ)) (𝟙_ _)).finrank_eq.symm.trans (finrank_unit t s))

private def Division (V : Completed t σ) := ∀ f : V ⟶ V, f ≠ 0 → IsIso f

variable (nd : NondegenerateTrace t σ)
include nd

private theorem iso_out (h : Division V) (i : Indecomposable W) (f : V ⟶ W)
    (ne : f ≠ 0) : IsIso f := by
  obtain ⟨g,hg,_⟩ := nonzero_pair nd f ne
  have := h _ hg
  exact iso_of_left_inverse i f ne (g ≫ inv (f ≫ g)) (by rw [← Category.assoc,IsIso.hom_inv_id])

private theorem iso_in (h : Division V) (i : Indecomposable W) (f : W ⟶ V)
    (ne : f ≠ 0) : IsIso f := by
  obtain ⟨g,_,hg⟩ := nonzero_pair nd f ne
  have := h _ hg
  exact iso_of_right_inverse i f ne (inv (g ≫ f) ≫ g) (by rw [Category.assoc,IsIso.inv_hom_id])

variable [CharZero k]

private theorem division_retract {l : List Bool}
    (r : Retract V ((I).obj (w l))) (i : Indecomposable V) : Division V := by
  induction l using WellFounded.induction (measure List.length).wf generalizing V with
  | h l ih =>
    by_cases old : ∃ m : List Bool, m.length < l.length ∧
        Nonempty (Retract V ((I).obj (w m)))
    · obtain ⟨m,lt,⟨q⟩⟩ := old
      exact ih m lt q i
    have fresh : NewAt V l := by
      intro m _ lt
      constructor
      · intro a
        by_contra ne
        obtain ⟨U,j,q,nz⟩ := nonzero_on_target k a ne
        have := iso_in nd (ih m lt q j) i (a ≫ q.r) nz
        exact old ⟨m,lt,⟨(asIso (a ≫ q.r)).retract.trans q⟩⟩
      · intro b
        by_contra ne
        obtain ⟨U,j,q,nz⟩ := nonzero_on_source k b ne
        have := iso_out nd (ih m lt q j) i (q.i ≫ b) nz
        exact old ⟨m,lt,⟨(asIso (q.i ≫ b)).symm.retract.trans q⟩⟩
    intro f ne
    obtain ⟨g,e⟩ := regular_new fresh r f
    have p : (f ≫ g) ≫ f ≫ g = f ≫ g := by rw [← Category.assoc,Category.assoc f g f,e]
    rcases idempotent_trivial i _ p with z | one
    · rw [← Category.assoc,z,zero_comp] at e
      exact (ne e.symm).elim
    · exact iso_of_left_inverse i f ne g one

private theorem division_indecomposable (i : Indecomposable V) : Division V := by
  by_contra bad
  apply i.1
  rw [IsZero.iff_id_eq_zero]
  apply detect_word
  intro Y f
  rw [Category.id_comp]
  by_contra ne
  let e := (I).mapIso (rowIso Y)
  have nz : f ≫ e.hom ≠ 0 := fun z => ne ((cancel_mono e.hom).mp (by rw [z,zero_comp]))
  obtain ⟨U,j,q,v⟩ := nonzero_on_target k _ nz
  have := iso_in nd (division_retract nd q j) i _ v
  exact bad (division_retract nd ((asIso ((f ≫ e.hom) ≫ q.r)).retract.trans q) i)

theorem schur_of_trace : SchurOnIndecomposables (C) :=
  fun _ _ i j f ne => iso_out nd (division_indecomposable nd i) j f ne

end CatLib.OrientedBrauer
