/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:28:33 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Matching
public import CatLib.RepresentationTheory.PartitionDiagram.OrbitBasis

/-! # A matching as an equality pattern

Number the pairs in order of their first endpoint. Equality of the
induced partitions determines the second endpoint of the first pair.
Deleting those two vertices recovers the remaining matching recursively.
-/

@[expose] public section
namespace CatLib.OrientedBrauer

/-- Positions of a tensor word, with the bracketing used by the row model. -/
def Places : List Bool → Type
  | [] => Empty
  | _ :: l => Unit ⊕ Places l

instance (l : List Bool) : Fintype (Places l) := by
  induction l with
  | nil => exact inferInstanceAs (Fintype Empty)
  | cons x l ih => exact inferInstanceAs (Fintype (Unit ⊕ Places l))

def swapFirst (A : Type) : Unit ⊕ (Unit ⊕ A) ≃ Unit ⊕ (Unit ⊕ A) :=
  (Equiv.sumAssoc Unit Unit A).symm.trans
    (((Equiv.sumComm Unit Unit).sumCongr (Equiv.refl A)).trans (Equiv.sumAssoc Unit Unit A))

variable {x : Bool} {l m n : List Bool}

namespace Insert

/-- Slide a new leftmost vertex into the specified position. -/
def places : ∀ {l m}, Insert x l m → (Unit ⊕ Places l ≃ Places m)
  | _, _, .here l => Equiv.refl _
  | _, _, .there _ p => (swapFirst _).trans ((Equiv.refl Unit).sumCongr p.places)

def partner (p : Insert x l m) : Places m := p.places (.inl ())

theorem eq_of_partner (p : Insert x l m) (q : Insert x n m) (h : p.partner = q.partner) :
    (⟨l,p⟩ : Σ w, Insert x w m) = ⟨n,q⟩ := by
  induction p generalizing n with
  | here l =>
    cases q with
    | here => rfl
    | there _ q =>
      exact (Sum.inl_ne_inr (show (Sum.inl () : Unit ⊕ Places l) = .inr q.partner from h)).elim
  | @there y l m p ih =>
    cases q with
    | here =>
      exact (Sum.inr_ne_inl (show (Sum.inr p.partner : Unit ⊕ Places m) = .inl () from h)).elim
    | there _ q =>
      have e := ih q (Sum.inr.inj (show (Sum.inr p.partner : Unit ⊕ Places m) = .inr q.partner from h))
      exact congrArg (fun z : Σ w, Insert x w m =>
        (⟨y :: z.1, .there y z.2⟩ : Σ w, Insert x w (y :: m))) e

end Insert

namespace Matching
variable {d : Bool → Bool}

/-- Block numbers are auxiliary. Only their fibers are used. -/
def blocks : ∀ {l}, Matching d l → Places l → ℕ
  | _, .nil => Empty.elim
  | _, .pair _ p a => Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) (Nat.succ ∘ a.blocks) ∘ p.places.symm)

def pattern (a : Matching d l) : Setoid (Empty ⊕ Places l) :=
  Setoid.ker (Sum.elim Empty.elim a.blocks)

@[simp] theorem blocks_insert (p : Insert (d x) l m) (a : Matching d l)
    (j : Unit ⊕ Places l) :
    (pair x p a).blocks (.inr (p.places j)) = Sum.elim (fun _ => 0) (Nat.succ ∘ a.blocks) j := by
  change Sum.elim _ _ (p.places.symm (p.places j)) = _
  rw [Equiv.symm_apply_apply]

theorem partner_iff (p : Insert (d x) l m) (a : Matching d l) (i : Places m) :
    (pair x p a).pattern.r (.inr (.inl ())) (.inr (.inr i)) ↔ i = p.partner := by
  obtain ⟨j,rfl⟩ := p.places.surjective i
  change 0 = (pair x p a).blocks (.inr (p.places j)) ↔ _
  rw [blocks_insert, Insert.partner, p.places.injective.eq_iff]
  cases j <;> simp

theorem pattern_injective : Function.Injective (pattern (d := d) (l := l)) := by
  intro a
  induction a with
  | nil => intro b _; cases b; rfl
  | @pair x l m p a ih =>
    intro b h
    cases b with
    | pair _ q b =>
      have e : p.partner = q.partner := by
        rw [← partner_iff q b, ← h, partner_iff]
      have z := p.eq_of_partner q e
      cases z
      congr 1
      apply ih
      apply Setoid.ext
      rintro (i|i) (j|j)
      · contradiction
      · contradiction
      · contradiction
      have eq := congrArg (fun S : Setoid (Empty ⊕ Places (x :: m)) =>
        S.r (.inr (.inr (p.places (.inr i)))) (.inr (.inr (p.places (.inr j))))) h
      let v (i : Places l) : Places (x :: m) := .inr (p.places (.inr i))
      change ((pair x p a).blocks (v i) = (pair x p a).blocks (v j)) =
        ((pair x p b).blocks (v i) = (pair x p b).blocks (v j)) at eq
      unfold v at eq
      simp only [blocks_insert, Sum.elim_inr, Function.comp_apply, Nat.succ.injEq] at eq
      exact eq.to_iff

end Matching
end CatLib.OrientedBrauer
