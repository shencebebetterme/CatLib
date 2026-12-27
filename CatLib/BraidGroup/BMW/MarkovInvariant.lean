/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, BMW/MarkovTrace/Proofs.
-/
module

public import CatLib.BraidGroup.MarkovNormalization
public import CatLib.BraidGroup.BMW.TowerExpectation

@[expose] public section

/-!
# The BMW Markov invariant of braids

We work on Artin braids modulo Markov moves. The trace is built by descent from tensor
representations and does not assume existence of a link invariant.
-/

namespace CatLib.BMWAlgebra

open ArtinBraid

variable {R : Type*} [CommRing R] {a z : Rˣ} {τ : ∀ n, BMWAlgebra R a z n →ₗ[R] R}

/-- Closing a braid algebraically, with writhe and loop normalization. -/
noncomputable def invariant (a z : Rˣ) (τ : ∀ n, BMWAlgebra R a z n →ₗ[R] R) :
    ∀ n, GroupOn n → R :=
  normalizedTrace a (delta a z) (fun n β => τ n (braid a z n β))

/-- The normalized value of the trace on a braid is invariant under Markov equivalence. -/
theorem IsMarkovFamily.invariant_eq_of_markovEquiv (h : IsMarkovFamily a z τ)
    {x y : Σ n, GroupOn n} (hxy : MarkovEquiv x y) :
    invariant a z τ x.1 x.2 = invariant a z τ y.1 y.2 := by
  refine normalizedTrace_eq_of_markovEquiv a (delta a z) (fun n β => τ n (braid a z n β))
    ?_ ?_ ?_ hxy
  · intro n β γ
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, h.comm]
  · intro n β
    rw [map_mul, GroupOn.σ, braid_generator, Units.val_mul, GroupOn.inclSucc, ← incl_braid a z (Nat.le_succ (n + 1)) β]
    exact h.mul_g _ _
  · intro n β
    rw [map_mul, map_inv, GroupOn.σ, braid_generator, Units.val_mul, GroupOn.inclSucc,
      ← incl_braid a z (Nat.le_succ (n + 1)) β]
    exact h.mul_g_inv _ _

/-- The algebraic Markov theorem for the BMW tower. Every inclusion is injective,
and the normalized Markov trace is unique. It is preserved by the bimodule projections
given by the last cup–cap, and after normalization it gives a Markov invariant. -/
theorem existsUnique_markovTrace (a z : Rˣ) (hδ : IsUnit (delta a z)) :
    (∀ n : ℕ, Function.Injective (incl a z (Nat.le_succ n))) ∧
    ∃ τ : ∀ n, BMWAlgebra R a z n →ₗ[R] R,
      (∀ σ, IsMarkovFamily a z σ ↔ σ = τ) ∧
      (∀ n, ∃ ε : BMWAlgebra R a z (n + 1) →ₗ[R] BMWAlgebra R a z n,
        (∀ x, eLast a z n * incl a z (Nat.le_succ (n + 1)) x * eLast a z n =
          delta a z • (incl a z (Nat.le_add_right n 2) (ε x) * eLast a z n)) ∧
        (∀ u v x, ε (incl a z (Nat.le_succ n) u * x * incl a z (Nat.le_succ n) v) =
          u * ε x * v) ∧
        (∀ u, ε (incl a z (Nat.le_succ n) u) = u) ∧
        ∀ x, τ n (ε x) = τ (n + 1) x) ∧
      ∀ {x y : Σ n, GroupOn n}, MarkovEquiv x y → invariant a z τ x.1 x.2 = invariant a z τ y.1 y.2 := by
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_isMarkovFamily a z hδ
  refine ⟨incl_succ_injective a z, τ, fun σ => ⟨huniq σ, fun e => e ▸ hτ⟩, fun n => ?_,
    hτ.invariant_eq_of_markovEquiv⟩
  obtain ⟨ε, he, hmul, hincl⟩ := exists_conditionalExpectation hδ.unit_spec n
  exact ⟨ε, he, hmul, hincl, fun x => hτ.apply_conditionalExpectation hδ.unit_spec (he x)⟩

end CatLib.BMWAlgebra
