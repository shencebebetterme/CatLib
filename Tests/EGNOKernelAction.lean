/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:03:09 +08:00
-/
import CatLib.RepresentationTheory.Projective.KernelAction

open CatLib.ProjectiveRep Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] [Finite E] {G A K P : Subgroup E}
    {χ : E → kˣ} {p n : ℕ} [Fact p.Prime]

example (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (ap : A ≤ P) (pg : P ≤ G) (inter : K ⊓ P = A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A) :
    ∃ L : Subgroup E, A ≤ L ∧ L ≤ P ∧
      ∀ x ∈ G, (∀ t ∈ P, ⁅x,t⁆ ∈ L) → RegularOver K A χ x := by
  obtain ⟨L, al, lp, _, crit, one⟩ := w.exists_action_kernel ak kg nk ab ap pg inter pp cop
  refine ⟨L, al, lp, fun x hx h b hb mem => ?_⟩
  have cen : ∀ t ∈ P, ∀ u ∈ K, ⁅⁅x,t⁆,u⁆ ∈ A ∧ χ ⁅⁅x,t⁆,u⁆ = 1 := fun t ht u hu =>
    ⟨(crit _ (lp (h t ht))).mp (h t ht) u hu, one _ (h t ht) u hu⟩
  have hit : ⁅x,b⁆ ∈ A := commutatorElement_inv b x ▸ A.inv_mem mem
  rw [← commutatorElement_inv x b, w.inv hit,
    w.commutator_kernel ak kg ap pg nk ab pp cop fixed hx cen hb hit, inv_one]

#print axioms InvariantWeight.scalar_of_coprime_indices
#print axioms InvariantWeight.exists_action_kernel
#print axioms InvariantWeight.orbit_factor_of_trivial_discrepancy
#print axioms InvariantWeight.exists_norm_factor
#print axioms InvariantWeight.commutator_power_of_orbit_factor
#print axioms InvariantWeight.commutator_of_orbit_factor
#print axioms InvariantWeight.kernel_orbit_factor
#print axioms InvariantWeight.commutator_kernel
