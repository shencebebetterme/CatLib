/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:54:01 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.AbelianComponent

/-! # Excluding components with a cyclic Sylow subgroup

This is the cyclic Sylow case of the component obstruction in R. A.
Liebler and J. E. Yellen, *In search of nonsolvable groups of central
type*, Pacific J. Math. 82 (1979), Theorem 2.1. Use the restriction to
abelian components and the elementary noncyclic centralizer obstruction.
-/

public section
namespace CatLib.IsCentralType

open Subgroup

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]

/-- A nontrivial group of central type cannot be cyclic. -/
theorem not_isCyclic (h : IsCentralType k G) [Nontrivial G] : ¬ IsCyclic G := by
  intro hc
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact h.not_isCyclic_centralizer hx inferInstance

/-- Each Sylow subgroup at a prime dividing the order is noncyclic. -/
theorem not_isCyclic_sylow (h : IsCentralType k G) {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (d : p ∣ Nat.card G) : ¬ IsCyclic P := by
  let : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr (P.ne_bot_of_dvd_card d)
  exact (h.sylow P).not_isCyclic

/-- A perfect subgroup meeting its distinct conjugates trivially cannot
possess a nontrivial cyclic Hall subgroup of order prime to the order of
its outer automorphism group. -/
theorem excludes_cyclic_component (h : IsCentralType k G)
    (E : Subgroup G) [Group.IsPerfect E]
    (conj : ∀ y : G, E.map (MulAut.conj y) = E ∨ Disjoint E (E.map (MulAut.conj y)))
    (P : Subgroup E) [IsCyclic P] (ne : P ≠ ⊥)
    (cop : Nat.Coprime (Nat.card P) P.index)
    (out : Nat.Coprime (Nat.card P) (MulAut.conj (G := E)).range.index) : False := by
  let : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr ne
  exact (h.abelian_hall_component E conj P cop out).not_isCyclic inferInstance

/-- In particular every prime dividing a perfect normal subgroup with a
cyclic Sylow subgroup must divide the order of its outer automorphism
group. -/
theorem dvd_outer_of_cyclic_sylow (h : IsCentralType k G)
    (E : Subgroup G) [E.Normal] [Group.IsPerfect E]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p E) [IsCyclic P] (d : p ∣ Nat.card E) :
    p ∣ (MulAut.conj (G := E)).range.index := by
  by_contra ho
  apply h.excludes_cyclic_component E (fun g => .inl (Subgroup.Normal.map_conj_eq E g))
    P (P.ne_bot_of_dvd_card d) P.card_coprime_index
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp P.2
  exact hm.symm ▸ (hp.out.coprime_pow_of_not_dvd ho).symm

/-- A nonabelian simple normal subgroup with a nontrivial cyclic Sylow
subgroup fails the component test whenever the Sylow prime is absent
from the outer automorphism group. -/
theorem excludes_simple_normal (h : IsCentralType k G)
    (E : Subgroup G) [E.Normal] [IsSimpleGroup E] (nonab : ¬ IsMulCommutative E)
    {p : ℕ} [Fact p.Prime] (P : Sylow p E) [IsCyclic P] (d : p ∣ Nat.card E)
    (out : ¬ p ∣ (MulAut.conj (G := E)).range.index) : False := by
  let : Group.IsPerfect E := Group.isPerfect_def.mpr
    ((inferInstance : (commutator E).Normal).eq_bot_or_eq_top.resolve_left
      (fun eq => nonab ((commutator_eq_bot_iff E).mp eq)))
  exact out (h.dvd_outer_of_cyclic_sylow E P d)

end CatLib.IsCentralType
