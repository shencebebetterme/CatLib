/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:22:38 +08:00
-/
module

public import CatLib.BraidGroup.Markov

@[expose] public section

/-!
# Markov normalization of a braid trace

Conjugacy invariance follows from the trace identity. If the two stabilisations multiply
the trace by the two reciprocal framing factors divided by the loop value, the normalized
trace descends to Markov equivalence classes. The statement itself does not require
the loop value to be invertible.
-/

namespace CatLib.ArtinBraid

open GroupOn

variable {R : Type*} [CommRing R] (a : Rˣ) (δ : R) (tr : ∀ n, GroupOn n → R)

/-- Remove the framing and multiply by one loop factor per strand after the first. -/
def normalizedTrace (n : ℕ) (β : GroupOn n) : R :=
  ((a ^ (-Multiplicative.toAdd (writhe n β)) : Rˣ) : R) * (δ ^ (n - 1) * tr n β)

private theorem normalizedTrace_step (n : ℕ) (β : GroupOn (n + 1)) (γ : GroupOn (n + 2))
    (k : ℤ) (hk : Multiplicative.toAdd (writhe (n + 2) γ) =
      Multiplicative.toAdd (writhe (n + 1) β) + k)
    (ht : δ * tr (n + 2) γ = ((a ^ k : Rˣ) : R) * tr (n + 1) β) :
    normalizedTrace a δ tr (n + 2) γ = normalizedTrace a δ tr (n + 1) β := by
  simp only [normalizedTrace, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel, hk, pow_succ]
  rw [mul_assoc (δ ^ n), ht, mul_left_comm (δ ^ n), ← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 4
  omega

/-- A trace with the two Markov recursions gives a function on Markov classes. -/
theorem normalizedTrace_eq_of_markovEquiv
    (hc : ∀ n (β γ : GroupOn n), tr n (β * γ) = tr n (γ * β))
    (hp : ∀ n (β : GroupOn (n + 1)), δ * tr (n + 2)
      (inclSucc (n + 1) β * σ (n := n + 2) (Fin.last n)) = (a : R) * tr (n + 1) β)
    (hm : ∀ n (β : GroupOn (n + 1)), δ * tr (n + 2)
      (inclSucc (n + 1) β * (σ (n := n + 2) (Fin.last n))⁻¹) =
      ((a⁻¹ : Rˣ) : R) * tr (n + 1) β)
    {x y : Σ n, GroupOn n} (h : MarkovEquiv x y) :
    normalizedTrace a δ tr x.1 x.2 = normalizedTrace a δ tr y.1 y.2 := by
  refine h.invariant _ fun hmve => hmve.invariant _ ?_ fun hstab => hstab.invariant _ ?_ ?_
  · intro n α β
    simp only [normalizedTrace, toAdd_writhe_mul, toAdd_writhe_inv]
    rw [hc n _ α, mul_inv_cancel_left]
    congr 4
    omega
  · rintro (_ | n) β i hi
    · exact Fin.elim0 i
    have hi' : i = Fin.last n := Fin.ext (by simpa using hi)
    subst i
    apply normalizedTrace_step a δ tr n β _ 1
    · rw [toAdd_writhe_mul, toAdd_writhe_σ, writhe_inclSucc]
    · simpa using hp n β
  · rintro (_ | n) β i hi
    · exact Fin.elim0 i
    have hi' : i = Fin.last n := Fin.ext (by simpa using hi)
    subst i
    apply normalizedTrace_step a δ tr n β _ (-1)
    · rw [toAdd_writhe_mul, toAdd_writhe_σ_inv, writhe_inclSucc]
    · simpa using hm n β

end CatLib.ArtinBraid
