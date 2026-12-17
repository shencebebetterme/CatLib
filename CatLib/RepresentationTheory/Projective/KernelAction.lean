/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:00:51 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ActionKernel
public import CatLib.RepresentationTheory.Projective.ScalarOrbit

/-! # Vanishing modulo the action kernel

An element x need only centralize the image of P acting on the abelian
section K/A. In the norm calculation each discrepancy [x,t] then lies
in the action kernel and its commutators with K have trivial weight.
Consequently there is no sign ambiguity even when K/A has even order.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
    (w : InvariantWeight G A χ)

include w

/-- The contribution of [x,t] disappears if its commutators with K
lie in A and have weight one. -/
theorem kernel_orbit_factor (nk : G ≤ normalizer (K : Set E))
    {x t b : E} (hx : x ∈ G) (ht : t ∈ G) (hb : b ∈ K)
    (cen : ∀ u ∈ K, ⁅⁅x,t⁆,u⁆ ∈ A ∧ χ ⁅⁅x,t⁆,u⁆ = 1) (mem : ⁅x,b⁆ ∈ A) :
    WeightFactor A χ (conj x (conj t b)) (conj t b) (χ ⁅x,b⁆) := by
  have hx' : conj x b ∈ K := (mem_normalizer_iff.mp (nk hx) b).mp hb
  have ht' : conj t (conj x b) ∈ K := (mem_normalizer_iff.mp (nk ht) _).mp hx'
  obtain ⟨hit, one⟩ := cen _ ht'
  exact w.orbit_factor_of_trivial_discrepancy ht mem
    ⟨_, hit, one, conj_eq_commutatorElement_mul⟩

variable [Finite E]

/-- If x centralizes the image of P on K/A and the resulting
discrepancies act without scalars, then x has trivial scalar on each
of its fixed cosets in K/A. -/
theorem commutator_kernel {p n : ℕ} [Fact p.Prime]
    (ak : A ≤ K) (kg : K ≤ G) (ap : A ≤ P) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x b : E} (hx : x ∈ G)
    (cen : ∀ t ∈ P, ∀ u ∈ K, ⁅⁅x,t⁆,u⁆ ∈ A ∧ χ ⁅⁅x,t⁆,u⁆ = 1)
    (hb : b ∈ K) (mem : ⁅x,b⁆ ∈ A) : χ ⁅x,b⁆ = 1 := by
  exact w.commutator_of_orbit_factor ak kg ap pg nk ab pp cop fixed hx
    (fun t ht => w.kernel_orbit_factor nk hx (pg ht) hb (cen t ht) mem) hb mem

end CatLib.ProjectiveRep.InvariantWeight
