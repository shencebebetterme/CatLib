/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:51:13 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ScalarOrbit

/-! # The commutator scalar for a centralizing action

Suppose P/A has no nonidentity fixed point on the abelian section K/A.
If x centralizes P/A and fixes bA, each conjugate of b under P has
the same commutator scalar with x. An ordered product over a Sylow
supplement of A is therefore enough to kill the scalar. In particular,
the argument also applies to sections of even order.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P T : Subgroup E} {χ : E → kˣ}
    (w : InvariantWeight G A χ)

include w

/-- Conjugation by a member of A contributes no scalar on G. -/
theorem factor_conj_of_mem {a z : E} (ha : a ∈ A) (hz : z ∈ G) :
    WeightFactor A χ (conj a z) z 1 := by
  have mem : ⁅z,a⁆ ∈ A := A.mul_mem (w.conj_mem hz ha) (A.inv_mem ha)
  refine ⟨⁅z,a⁆⁻¹, A.inv_mem mem, ?_, ?_⟩
  · rw [w.inv mem, w.commutator hz ha, inv_one]
  · rw [commutatorElement_inv, conj_eq_commutatorElement_mul]

/-- The commutator weight on a fixed coset is unchanged on conjugating
that coset by an element centralizing x modulo A. -/
theorem central_orbit_factor {x t b : E} (hx : x ∈ G) (ht : t ∈ G) (hb : b ∈ G)
    (cen : ⁅x,t⁆ ∈ A) (mem : ⁅x,b⁆ ∈ A) :
    WeightFactor A χ (conj x (conj t b)) (conj t b) (χ ⁅x,b⁆) := by
  have hx' : conj x b ∈ G := G.mul_mem (G.mul_mem hx hb) (G.inv_mem hx)
  have ht' : conj t (conj x b) ∈ G := G.mul_mem (G.mul_mem ht hx') (G.inv_mem ht)
  exact w.orbit_factor_of_trivial_discrepancy ht mem (w.factor_conj_of_mem cen ht')

variable [Finite E]

/-- The order of the supplement kills the scalar, without the extra
factor of two needed for permutations of the orbit by x. -/
theorem commutator_central_power (kg : K ≤ G) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (prod : A ⊔ T = P) (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x b : E} (hx : x ∈ G) (cen : ∀ t ∈ T, ⁅x,t⁆ ∈ A) (hb : b ∈ K) (mem : ⁅x,b⁆ ∈ A) :
    χ ⁅x,b⁆ ^ Nat.card T = 1 := by
  have tg : T ≤ G := (le_sup_right.trans prod.le).trans pg
  exact w.commutator_power_of_orbit_factor kg pg nk ab prod fixed hx hb
    (fun t ht => w.central_orbit_factor hx (tg ht) (kg hb) (cen t ht) mem)

/-- Vanishing on the x-fixed cosets of K/A when x centralizes P/A.
Only the coprimality of [K:A] with p is required. -/
theorem commutator_central {p n : ℕ} [Fact p.Prime]
    (ak : A ≤ K) (kg : K ≤ G) (ap : A ≤ P) (pg : P ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (pp : A.relIndex P = p ^ n) (cop : ¬ p ∣ A.relIndex K)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A)
    {x b : E} (hx : x ∈ G) (cen : ∀ t ∈ P, ⁅x,t⁆ ∈ A) (hb : b ∈ K) (mem : ⁅x,b⁆ ∈ A) :
    χ ⁅x,b⁆ = 1 := by
  exact w.commutator_of_orbit_factor ak kg ap pg nk ab pp cop fixed hx
    (fun t ht => w.central_orbit_factor hx (pg ht) (kg hb) (cen t ht) mem) hb mem

end CatLib.ProjectiveRep.InvariantWeight
