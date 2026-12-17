/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:00:54 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Triangular
public import CatLib.RepresentationTheory.PartitionDiagram.YoungPolynomial
public import CatLib.RepresentationTheory.PartitionDiagram.DimensionSpecialize
public import CatLib.RepresentationTheory.PartitionDiagram.CategoricalTrace

/-! # The dimension polynomial of a labeled object

Use the constant Gram matrix of the Young summands and the triangular
system of multiplicities to subtract shorter rows. At n ≥ 2|λ| the
resulting polynomial computes the dimension of the padded Specht
representation. This identifies it with the polynomial in EGNO 9.12.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {t u : k} {r s : ℕ}

/-- The Gram matrix determines the multiplicities one row at a time. -/
theorem stable_multiplicity (p : Nat.Partition r) (q : Nat.Partition s)
    (ht : Stable t r) (hu : Stable u r) :
    pairing (labeled t p) (piece t q) = pairing (labeled u p) (piece u q) := by
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    have dec (v : k) (hv : Stable v r) :
        pairing (piece v p) (piece v q) =
          (∑ i ∈ Finset.range r, ∑ a : Nat.Partition i,
            pairing (labeled v a) (piece v p) * pairing (labeled v a) (piece v q)) +
          pairing (labeled v p) (piece v q) :=
      (pairingValue (piece v q)).triangular hv p
    have e := pairing_piece t u p q
    rw [dec t ht,dec u hu] at e
    have low : (∑ i ∈ Finset.range r, ∑ a : Nat.Partition i,
        pairing (labeled t a) (piece t p) * pairing (labeled t a) (piece t q)) =
        ∑ i ∈ Finset.range r, ∑ a : Nat.Partition i,
        pairing (labeled u a) (piece u p) * pairing (labeled u a) (piece u q) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a _ => ?_
      have l := Finset.mem_range.mp hi
      rw [ih i l a p (ht.mono l.le) (hu.mono l.le),
        ih i l a q (ht.mono l.le) (hu.mono l.le)]
    rw [low] at e
    exact add_left_cancel e

omit [IsAlgClosed k] in
theorem stable_neg_one (r : ℕ) : Stable (-1:k) r := by
  intro n e
  have nz : ((n+1:ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact (nz (by rw [Nat.cast_add,Nat.cast_one,← e,neg_add_cancel])).elim

omit [IsAlgClosed k] in
/-- Compute the multiplicities once at −1. Each summation involves
strictly smaller partitions. -/
def dimensionPolynomial (k : Type) [Field k] [CharZero k] {r : ℕ} (p : Nat.Partition r) :
    Polynomial k :=
  schurPolynomial k p - ∑ i : Fin r, ∑ a : Nat.Partition i.val,
    C (pairing (labeled (-1:k) a) (piece (-1:k) p)) * dimensionPolynomial k a
termination_by r
decreasing_by exact i.isLt

/-- EGNO 9.12.5(i). The only possible exceptions are nonnegative
integers strictly below twice the size of the partition. -/
theorem dimension_labeled (p : Nat.Partition r) (h : Stable t r) :
    dimension (labeled t p) = (dimensionPolynomial k p).eval t := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have d : dimension (piece t p) = (∑ i ∈ Finset.range r, ∑ a : Nat.Partition i,
        pairing (labeled t a) (piece t p) * dimension (labeled t a)) +
        dimension (labeled t p) := (dimensionValue t).triangular h p
    rw [dimension_retract (pieceRetract t p),piece_projector,rowTrace_projector] at d
    rw [dimensionPolynomial,eval_sub,d]
    symm
    apply sub_eq_of_eq_add'
    congr 1
    rw [eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eval_mul,eval_C,ih i.val i.isLt a (h.mono i.isLt.le),
      stable_multiplicity a p (h.mono i.isLt.le) (stable_neg_one _)]

/-- The polynomial evaluates to the ordinary dimension for every
large enough symmetric group, not just infinitely many of them. -/
theorem dimensionPolynomial_nat (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (p : Nat.Partition r) (n : ℕ) (h : 2*r ≤ n) :
    (dimensionPolynomial k p).eval (n:k) =
      (Module.finrank k (Specht.representation k
        (Specht.pad n p (by have := Specht.firstRow_le p; omega))) : k) := by
  have hs : Stable (n:k) r := fun m e => (Nat.cast_injective (R := k) e) ▸ h
  obtain ⟨e⟩ := interpolate_pad k n p (by have := Specht.firstRow_le p; omega)
  rw [← dimension_labeled p hs,dimension_specialize,← fdTrace_id k n,
    ← fdTrace_id k n,← e.hom_inv_id,fdTrace_cyclic,e.inv_hom_id]

end CatLib.PartitionDiagram
