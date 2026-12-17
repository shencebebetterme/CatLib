/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:02:17 +08:00
-/
import CatLib.RepresentationTheory.PartitionDiagram.SpechtInterpolation

open CategoryTheory MonoidalCategory CatLib CatLib.PartitionDiagram

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {r : ℕ}

example (p : Nat.Partition r) : ∃! P : Polynomial k, InterpolatesSpecht p P := by
  exact ⟨dimensionPolynomial k p, (interpolatesSpecht_iff p _).mpr rfl,
    fun _ h => (interpolatesSpecht_iff p _).mp h⟩

example (p : Nat.Partition r) (P : Polynomial k) (hp : InterpolatesSpecht p P)
    (t : k) (ht : ∀ n : ℕ, n < 2 * r → t ≠ (n:k)) :
    ((symmetricRibbon (DeligneRep t)).trace (𝟙 (labeled t p))).asHom =
      P.eval t • 𝟙 (𝟙_ (DeligneRep t)) :=
  trace_labeled p hp t ht

example (p : Nat.Partition r) (n : ℕ) (large : 2 * r ≤ n) :
    dimension (labeled (n:k) p) = (dimensionPolynomial k p).eval (n:k) :=
  dimension_labeled p (fun _ e => (Nat.cast_injective (R := k) e) ▸ large)

#print axioms interpolate_injective_rows
#print axioms interpolate_injective_on
#print axioms Stable.iso
#print axioms loops_perm_left
#print axioms loops_perm_right
#print axioms piece_projector
#print axioms pairing_retract
#print axioms pairing_piece
#print axioms Stable.symbol_faithful
#print axioms pairing_corner
#print axioms pairing_leading
#print axioms AdditiveValue.expand
#print axioms AdditiveValue.triangular
#print axioms stable_multiplicity
#print axioms dimensionPolynomial
#print axioms dimension_labeled
#print axioms dimensionPolynomial_nat
#print axioms interpolatesSpecht_iff
#print axioms trace_labeled
