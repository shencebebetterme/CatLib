/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:01:30 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.DimensionPolynomial

/-! # Interpolation of irreducible dimensions in EGNO 9.12.5(i) -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory Polynomial
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {r : ℕ}

/-- Agreement with the dimension of the padded irreducible for all
sufficiently large nonnegative integers. -/
def InterpolatesSpecht (p : Nat.Partition r) (P : Polynomial k) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ h : r + Specht.firstRow p ≤ n,
    P.eval (n:k) = (Module.finrank k (Specht.representation k (Specht.pad n p h)) : k)

theorem interpolatesSpecht_iff (p : Nat.Partition r) (P : Polynomial k) :
    InterpolatesSpecht p P ↔ P = dimensionPolynomial k p := by
  constructor
  · rintro ⟨N,h⟩
    apply eq_of_infinite_eval_eq
    let f (m : ℕ) := ((N + 2*r + m : ℕ) : k)
    have inj : Function.Injective f :=
      fun a b e => Nat.add_left_cancel (Nat.cast_injective (R := k) e)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨m,rfl⟩
    have le := Specht.firstRow_le p
    change P.eval (f m) = (dimensionPolynomial k p).eval (f m)
    unfold f
    rw [h _ (by omega) (by omega),dimensionPolynomial_nat k p _ (by omega)]
  · rintro rfl
    exact ⟨2*r,fun n hn _ => dimensionPolynomial_nat k p n hn⟩

/-- EGNO 9.12.5(i), expressed directly using the categorical trace.
The finite exceptional set may be taken to be 0, ..., 2|λ| − 1. -/
theorem trace_labeled (p : Nat.Partition r) {P : Polynomial k} (hp : InterpolatesSpecht p P)
    (t : k) (ht : ∀ n : ℕ, n < 2*r → t ≠ (n:k)) :
    ((symmetricRibbon (DeligneRep t)).trace (𝟙 (labeled t p))).asHom =
      P.eval t • 𝟙 (𝟙_ (DeligneRep t)) := by
  have h : Stable t r := fun n e => le_of_not_gt fun lt => ht n lt e
  rw [dimension_eq_trace,dimension_labeled p h,(interpolatesSpecht_iff p P).mp hp]

end CatLib.PartitionDiagram
