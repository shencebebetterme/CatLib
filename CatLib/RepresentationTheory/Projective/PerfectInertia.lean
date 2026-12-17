/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:32:23 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Inertia
public import CatLib.RepresentationTheory.Projective.ComponentPowers
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Outer automorphisms and the order of a perfect normal subgroup

For a perfect normal subgroup of a group of central type, the orbit of
a projective constituent already comes from outer automorphisms. Thus
every odd prime valuation of the subgroup order forces the corresponding
prime into the outer automorphism group. This argument imposes no
restriction on the Sylow subgroups themselves.
-/

public section
namespace CatLib

open Subgroup

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- A subgroup of the quotient containing the image of the centralizer
has index dividing the order of the outer automorphism group. -/
theorem ProjectiveRep.index_dvd_outer {I : Subgroup (G ⧸ N)}
    (h : centralizer (N : Set G) ≤ I.comap (QuotientGroup.mk' N)) :
    I.index ∣ (MulAut.conj (G := N)).range.index := by
  let H := (MulAut.conj (G := N)).range
  let f : G →* MulAut N := MulAut.conjNormal
  have le : H ≤ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, MulAut.conjNormal_val⟩
  have inner : H.comap f ≤ I.comap (QuotientGroup.mk' N) := by
    intro y hy
    obtain ⟨x, hx⟩ := (show f y ∈ H from hy)
    have e : (x : G)⁻¹ * y ∈ centralizer (N : Set G) := by
      rw [mem_centralizer_iff]
      intro t ht
      have eq : (x : G) * t * (x : G)⁻¹ = y * t * y⁻¹ :=
        congrArg (fun g : MulAut N => (g ⟨t, ht⟩ : G)) hx
      calc
        t * ((x : G)⁻¹ * y) = (x : G)⁻¹ * (x * t * (x : G)⁻¹) * y := by group
        _ = _ := by rw [eq]; group
    have mem := h e
    rw [mem_comap, map_mul, map_inv, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr x.property, inv_one, one_mul] at mem
    exact mem
  rw [← I.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
  refine (index_dvd_of_le inner).trans ?_
  rw [index_comap]
  exact relIndex_dvd_index_of_le le

namespace IsCentralType

variable {k : Type*} [Field k] [IsAlgClosed k] [Finite G]

/-- In the perfect case the inertia index divides the order of the
outer automorphism group, even if the conjugation action is not faithful. -/
theorem perfect_inertia (h : IsCentralType k G) (E : Subgroup G) [E.Normal]
    [Group.IsPerfect E] :
    ∃ (I : Subgroup (G ⧸ E)) (d : ℕ), IsCentralType k I ∧ 0 < d ∧
      Nat.card E = I.index * d^2 ∧ I.index ∣ (MulAut.conj (G := E)).range.index := by
  obtain ⟨I, d, c, pos, eq, cent⟩ := h.exists_inertia E
  exact ⟨I, d, c, pos, eq, ProjectiveRep.index_dvd_outer (cent.1 inferInstance)⟩

/-- A prime appearing to odd exponent in the order of a perfect normal
subgroup must divide the order of its outer automorphism group. -/
theorem dvd_outer_of_odd_valuation (h : IsCentralType k G) (E : Subgroup G) [E.Normal]
    [Group.IsPerfect E] {p : ℕ} (odd : Odd ((Nat.card E).factorization p)) :
    p ∣ (MulAut.conj (G := E)).range.index := by
  obtain ⟨I, d, _, pos, eq, out⟩ := h.perfect_inertia E
  by_contra np
  have ni : ¬ p ∣ I.index := fun hd => np (hd.trans out)
  rw [eq, pow_two, Nat.factorization_mul I.index_ne_zero_of_finite (mul_pos pos pos).ne',
    Nat.factorization_mul pos.ne' pos.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ni, zero_add] at odd
  exact (Nat.not_even_iff_odd.mpr odd) ⟨_, rfl⟩

end IsCentralType
end CatLib
