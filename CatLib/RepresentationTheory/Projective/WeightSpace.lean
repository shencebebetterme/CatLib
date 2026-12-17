/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:59:46 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightModel
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Spans of subgroups in the induced model

The matrices from a subgroup span a unital algebra. The coefficient
at the identity coset is cyclic on this algebra. Its translates detect
every nonzero element, even without a choice of coset representatives.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
variable {D : Type*} [Ring D] [Algebra k D]
namespace WeightModel

variable (M : WeightModel G A χ D)

/-- Linear span of the matrices indexed by a subgroup. -/
def space (K : Subgroup E) : Submodule k D := Submodule.span k (M.ρ '' (K : Set E))

theorem mem {g : E} (hg : g ∈ K) : M.ρ g ∈ M.space K :=
  Submodule.subset_span ⟨g, hg, rfl⟩

theorem one_mem (K : Subgroup E) : (1 : D) ∈ M.space K :=
  M.one ▸ M.mem K.one_mem

theorem mono (h : K ≤ P) : M.space K ≤ M.space P :=
  Submodule.span_le.mpr (by rintro _ ⟨g,hg,rfl⟩; exact M.mem (h hg))

theorem induction {p : ∀ v : D, v ∈ M.space K → Prop} {v : D} (hv : v ∈ M.space K)
    (base : ∀ g (hg : g ∈ K), p (M.ρ g) (M.mem hg)) (zero : p 0 (M.space K).zero_mem)
    (add : ∀ u v (a : u ∈ M.space K) (b : v ∈ M.space K),
      p u a → p v b → p (u+v) ((M.space K).add_mem a b))
    (smul : ∀ (c : k) v (a : v ∈ M.space K),
      p v a → p (c • v) ((M.space K).smul_mem c a)) : p v hv := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨g,hg,rfl⟩ := hv; exact base g hg
  | zero => exact zero
  | add u v _ _ hu hv => exact add u v _ _ hu hv
  | smul c v _ hv => exact smul c v _ hv

theorem mul_mem (kg : K ≤ G) {u v : D} (hu : u ∈ M.space K) (hv : v ∈ M.space K) :
    u*v ∈ M.space K := by
  induction u, hu using M.induction with
  | base g hg =>
    induction v, hv using M.induction with
    | base h hh => rw [← M.mul (kg hg) (kg hh)]; exact M.mem (K.mul_mem hg hh)
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact (M.space K).add_mem a b
    | smul c _ _ a => rw [mul_smul_comm]; exact (M.space K).smul_mem c a
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact (M.space K).add_mem a b
  | smul c _ _ a => rw [smul_mul_assoc]; exact (M.space K).smul_mem c a

theorem inv_mul {g : E} (hg : g ∈ G) : M.ρ g⁻¹ * M.ρ g = 1 := by
  rw [← M.mul (G.inv_mem hg) hg, inv_mul_cancel, M.one]

theorem mul_inv {g : E} (hg : g ∈ G) : M.ρ g * M.ρ g⁻¹ = 1 := by
  rw [← M.mul hg (G.inv_mem hg), mul_inv_cancel, M.one]

theorem conj_eq {x t : E} (hx : x ∈ G) (ht : t ∈ G) :
    M.ρ (conj x t) = M.ρ x * M.ρ t * M.ρ x⁻¹ := by
  rw [conj_apply, M.mul (G.mul_mem hx ht) (G.inv_mem hx), M.mul hx ht]

theorem conj_mem {x : E} (hx : x ∈ G) (nx : x ∈ normalizer (K : Set E)) (kg : K ≤ G)
    {u : D} (hu : u ∈ M.space K) : M.ρ x * u * M.ρ x⁻¹ ∈ M.space K := by
  induction u, hu using M.induction with
  | base t ht =>
    rw [← M.conj_eq hx (kg ht)]
    exact M.mem ((mem_normalizer_iff.mp nx _).mp ht)
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add, add_mul]; exact (M.space K).add_mem a b
  | smul c _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact (M.space K).smul_mem c a

theorem commutator {x t : E} (hx : x ∈ G) (ht : t ∈ G) (h : ⁅x,t⁆ ∈ A) :
    M.ρ (conj x t) = (χ ⁅x,t⁆ : k) • M.ρ t := by
  rw [conj_eq_commutatorElement_mul, M.mul (G.commutator_le_self
    (commutator_mem_commutator hx ht)) ht, M.scalar h, smul_mul_assoc, one_mul]

theorem trace_conj (w : InvariantWeight G A χ) {x : E} (hx : x ∈ G) {v : D}
    (hv : v ∈ M.space G) : M.τ (M.ρ x * v * M.ρ x⁻¹) = M.τ v := by
  induction v, hv using M.induction with
  | base t ht =>
    rw [← M.conj_eq hx ht]
    by_cases ha : t ∈ A
    · rw [M.scalar (w.conj_mem hx ha), w.invariant hx ha, M.scalar ha]
    · have ne : conj x t ∉ A := fun h => ha ((mem_normalizer_iff.mp (w.normal hx) _).mpr h)
      rw [M.vanish (g := conj x t) (G.mul_mem (G.mul_mem hx ht) (G.inv_mem hx)) ne, M.vanish ht ha]
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add, add_mul, map_add, a, b, map_add]
  | smul c _ _ a => rw [mul_smul_comm, smul_mul_assoc, map_smul, a, map_smul]

end WeightModel
end CatLib.ProjectiveRep
