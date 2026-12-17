/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:11:04 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CentralCharacter
public import Mathlib.GroupTheory.Nilpotent

/-! # A local solvability case of EGNO 7.12.23

A nonidentity element of a group of central type must have a commuting
partner whose projective lift does not commute with its lift. In particular
its centralizer cannot be cyclic. This gives solvability when the elements
of order prime to a fixed prime outside a solvable normal subgroup have
cyclic centralizers.
-/

public section
namespace CatLib
open Module
variable {k G : Type*} [Field k] [Group G]

namespace ProjectiveRep
variable {ψ : G → G → kˣ} (X : ProjectiveRep ψ)

/-- Powers of one element commute even after taking projective lifts. -/
theorem commute_lifts_pow (g : G) (m n : ℕ) :
    Commute (X.ρ (g ^ m)) (X.ρ (g ^ n)) := by
  have h (i : ℕ) : ∃ c : k, X.ρ (g ^ i) = c • X.ρ g ^ i := by
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i hi =>
      obtain ⟨a, ha⟩ := hi
      refine ⟨(ψ (g ^ i) g : k)⁻¹ * a, ?_⟩
      rw [pow_succ, pow_succ, mul_smul, ← smul_mul_assoc, ← ha,
        X.ρ_mul, inv_smul_smul₀ (ψ _ _).ne_zero]
  obtain ⟨a, ha⟩ := h m
  obtain ⟨b, hb⟩ := h n
  rw [ha, hb]
  exact ((Commute.refl _).pow_pow m n).smul_right b |>.smul_left a

variable [Finite G]
    (b : Basis G k (End k X.V)) (hb : ∀ g, b g = X.ρ g)

include hb in
/-- A nontrivial element cannot have its projective lift commute with the
lifts of its entire centralizer. Conjugating the lift and summing would make
a scalar operator with a nonzero coefficient at that element. -/
theorem exists_noncommuting_lift (hcard : (Nat.card G : k) ≠ 0)
    (g : G) (hg : g ≠ 1) :
    ∃ t ∈ Subgroup.centralizer ({g} : Set G), ¬Commute (X.ρ t) (X.ρ g) := by
  classical
  let := Fintype.ofFinite G
  by_contra! h
  let A (t : G) : End k X.V := (ψ t t⁻¹ : k)⁻¹ • ((X.ρ t * X.ρ g) * X.ρ t⁻¹)
  have hA (t : G) : A t * X.ρ t = X.ρ t * X.ρ g := by
    have hi : IsUnit (X.ρ t) := (End.isUnit_iff _).mpr (X.ρ_bijective t)
    have ht : X.ρ t⁻¹ * X.ρ t = (ψ t t⁻¹ : k) • 1 := by
      apply hi.mul_right_inj.mp
      rw [← mul_assoc, X.ρ_mul, mul_inv_cancel, X.ρ_one,
        smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    dsimp [A]
    rw [smul_mul_assoc, mul_assoc, ht, mul_smul_comm, mul_one,
      inv_smul_smul₀ (ψ _ _).ne_zero]
  have hc (s t : G) : X.ρ s * A t = A (s * t) * X.ρ s := by
    apply ((End.isUnit_iff _).mpr (X.ρ_bijective t)).mul_left_inj.mp
    rw [mul_assoc, hA, ← mul_assoc, mul_assoc (A _), X.ρ_mul s t,
      smul_mul_assoc, mul_smul_comm, hA]
  let T := ∑ t : G, A t
  have hT : T ∈ Subalgebra.center k (End k X.V) := by
    apply Subalgebra.mem_center_iff.mpr
    intro f
    have hf : f ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨s, rfl⟩ := hf
      rw [hb]
      dsimp [T]
      rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hc]
      exact Equiv.sum_comp (Equiv.mulLeft s) (fun t ↦ A t * X.ρ s)
    | zero => rw [zero_mul, mul_zero]
    | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | smul c a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hT
  obtain ⟨c, hc⟩ := hT
  have hz : b.coord g T = 0 := by
    rw [← hc, Algebra.algebraMap_eq_smul_one, ← X.ρ_one, ← hb]
    simp [Basis.coord_apply, Ne.symm hg]
  let H := Subgroup.centralizer ({g} : Set G)
  have ht (t : G) : b.coord g (A t) = if t ∈ H then 1 else 0 := by
    split
    next ht =>
      have he : A t = X.ρ g :=
        ((End.isUnit_iff _).mpr (X.ρ_bijective t)).mul_left_inj.mp
          ((hA t).trans (h t ht).eq)
      rw [he, ← hb]
      simp [Basis.coord_apply]
    next ht =>
      have hn : t * g * t⁻¹ ≠ g := fun e ↦ ht
        (Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp e))
      dsimp [A]
      rw [X.ρ_mul, smul_mul_assoc, X.ρ_mul, ← hb]
      simp [Basis.coord_apply, hn]
  have hf : (Nat.card H : k) = 0 := by
    dsimp [T] at hz
    rw [map_sum] at hz
    simp_rw [ht] at hz
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole] using hz
  obtain ⟨d, hd⟩ := H.card_subgroup_dvd_card
  rw [hd, Nat.cast_mul, hf, zero_mul] at hcard
  exact hcard rfl

end ProjectiveRep

namespace IsCentralType

variable [Finite G] [IsAlgClosed k]

/-- The centralizer of every nonidentity element is noncyclic. -/
theorem not_isCyclic_centralizer (h : IsCentralType k G) {g : G} (hg : g ≠ 1) :
    ¬ IsCyclic (Subgroup.centralizer ({g} : Set G)) := by
  intro hc
  let H := Subgroup.centralizer ({g} : Set G)
  obtain ⟨ψ, X, _, b, hb⟩ := h.exists_projective_basis
  obtain ⟨t, ht, hn⟩ := X.exists_noncommuting_lift b hb h.card_ne_zero_in_field g hg
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := H)
  have hp (x : G) (hx : x ∈ H) : ∃ m : ℕ, a.val ^ m = x := by
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (ha ⟨x, hx⟩)
    exact ⟨m, congrArg Subtype.val hm⟩
  obtain ⟨m, hm⟩ := hp t ht
  obtain ⟨n, hn'⟩ := hp g (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  exact hn (by rw [← hm, ← hn']; exact X.commute_lifts_pow _ m n)

/-- A solvability case of EGNO 7.12.23. The local hypothesis alone allows
nonsolvable groups, for instance the alternating group on five letters
with p = 2 and trivial N. For a group of central type the quotient by N
must be a p-group. -/
theorem isSolvable_of_cyclic_centralizers (h : IsCentralType k G)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (p : ℕ) [hp : Fact p.Prime]
    (hloc : ∀ g : G, g ∉ N → ¬ p ∣ orderOf g →
      IsCyclic (Subgroup.centralizer ({g} : Set G))) : Group.IsSolvable G := by
  have hq : IsPGroup p (G ⧸ N) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (orderOf_pos x).ne' p hp.out.ne_one
    refine ⟨e, ?_⟩
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    by_contra hn
    have hg : x ^ p ^ e ≠ 1 := by
      intro hz
      exact hn (by rw [hz]; exact N.one_mem)
    apply h.not_isCyclic_centralizer hg (hloc _ hn ?_)
    have hd : orderOf (x ^ p ^ e) ∣ m := by
      rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← he, pow_orderOf_eq_one]
    exact fun hd' ↦ hm (hd'.trans hd)
  have := hq.isNilpotent
  exact Group.isSolvable_of_subgroup_quotient N

end IsCentralType
end CatLib
