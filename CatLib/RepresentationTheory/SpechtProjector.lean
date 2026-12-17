/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:25:54 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungSymmetrizer

/-! # Primitive orthogonal Young projectors

Maschke's theorem gives regularity of the group algebra. This suffices
both to normalize the Young symmetrizers and to turn triangular vanishing
into vanishing in both directions. The scalar corner argument of the
rectangular case applies without change to the resulting projectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra

/-- Every element of a semisimple ring admits an inner inverse. -/
private theorem inner_inverse {A : Type*} [Ring A] [IsSemisimpleRing A] (x : A) :
    ∃ a, x * a * x = x := by
  obtain ⟨e,he,eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (show e ∈ Ideal.span {x} by
    rw [eq]; exact Ideal.subset_span (Set.mem_singleton e))
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (show x ∈ Ideal.span {e} by
    rw [← eq]; exact Ideal.subset_span (Set.mem_singleton x))
  exact ⟨a, by rw [mul_assoc, ha, ← hb, mul_assoc, he.eq]⟩

variable (k : Type*) [Field k] [CharZero k] {n : ℕ} {p q : Nat.Partition n}
local notation "G" => Perm (Fin n)

private theorem order_ne_zero (n : ℕ) : NeZero (Nat.card (Perm (Fin n)) : k) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

namespace Tableau
variable (T : Tableau p) (U : Tableau q)

theorem disjoint (ne : p ≠ q) (a : k[G]) : T.young k * a * U.young k = 0 := by
  rcases le_total U.weight T.weight with le | le
  · exact T.triangular k U ne le a
  let := order_ne_zero k n
  obtain ⟨b,hb⟩ := inner_inverse (T.young k * a * U.young k)
  rw [← hb,mul_assoc,mul_assoc (T.young k * a),← mul_assoc (U.young k),
    ← mul_assoc (U.young k * b),← mul_assoc (U.young k * b),U.triangular k T ne.symm le b]
  simp

theorem normalize : ∃ c : k, c • (T.young k * T.young k) = T.young k := by
  let := order_ne_zero k n
  obtain ⟨a,h⟩ := inner_inverse (T.young k)
  obtain ⟨c,e⟩ := T.sandwich_linear k a
  exact ⟨c,e.symm.trans h⟩

end Tableau

variable (p)

/-- The primitive Young idempotent in the chosen numbering of the shape. -/
def projector : k[G] := ((tableau p).normalize k).choose • (tableau p).young k

theorem projector_young : projector k p * (tableau p).young k = (tableau p).young k := by
  rw [projector,smul_mul_assoc]
  exact ((tableau p).normalize k).choose_spec

theorem projector_ne_zero : projector k p ≠ 0 := by
  intro h
  apply (tableau p).young_ne_zero k
  rw [← projector_young k p,h,zero_mul]

@[simp] theorem projector_idem : projector k p * projector k p = projector k p := by
  conv_lhs => rhs; unfold projector
  rw [mul_smul_comm,projector_young]
  rfl

theorem projector_corner (a : k[G]) : ∃ c : k, projector k p * a * projector k p = c • projector k p := by
  obtain ⟨c,h⟩ := (tableau p).sandwich_linear k a
  refine ⟨c,?_⟩
  conv_rhs => rhs; rw [← projector_idem k p]
  simp only [projector,smul_mul_assoc,mul_smul_comm,h,smul_smul]
  congr 1
  ac_rfl

variable {p}

theorem orthogonal (ne : p ≠ q) (a : k[G]) : projector k p * a * projector k q = 0 := by
  simp only [projector,smul_mul_assoc,mul_smul_comm,(tableau p).disjoint k (tableau q) ne a,
    smul_zero]

/-- The Specht module, as a left ideal of the symmetric group algebra. -/
def space (p : Nat.Partition n) : Ideal k[G] := Ideal.span {projector k p}

theorem projector_mem (p : Nat.Partition n) : projector k p ∈ space k p :=
  Ideal.subset_span (Set.mem_singleton _)

instance simple_space (p : Nat.Partition n) : IsSimpleModule k[G] (space k p) := by
  let := order_ne_zero k n
  exact RectangularTableau.simple_span_of_sandwich (projector_ne_zero k p) (projector_corner k p)

theorem projector_kills (ne : p ≠ q) (x : space k q) : projector k p • x = 0 := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp x.property
  apply Subtype.ext
  change projector k p * x.val = 0
  rw [← ha,← mul_assoc,orthogonal k ne]

end CatLib.Specht
