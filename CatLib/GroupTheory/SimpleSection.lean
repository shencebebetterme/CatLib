/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:35:51 +08:00
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Index

/-! # Solvable subgroups on simple sections

An index bound passed to an arbitrary subgroup need not be a divisibility
bound. Restricting to a normal subgroup and projecting to a quotient do
preserve divisibility. Following a nonsolvable factor down a composition
series therefore gives a single nonabelian simple section on which all
solvable subgroup indices descend by divisibility.
-/

@[expose] public section
namespace CatLib

open Subgroup Group

universe u v

/-- A group section is a quotient of a subgroup. -/
def IsGroupSection (S G : Type*) [Group S] [Group G] : Prop :=
  ∃ (K : Subgroup G) (q : K →* S), Function.Surjective q

namespace IsGroupSection

variable {G H S : Type*} [Group G] [Group H] [Group S]

theorem of_subgroup (h : IsGroupSection S H) {i : H →* G} (hi : Function.Injective i) :
    IsGroupSection S G := by
  obtain ⟨K, q, hq⟩ := h
  let e := (K.equivMapOfInjective i hi).symm
  exact ⟨K.map i, q.comp e.toMonoidHom, hq.comp e.surjective⟩

theorem of_quotient (h : IsGroupSection S H) {π : G →* H} (hp : Function.Surjective π) :
    IsGroupSection S G := by
  obtain ⟨K, q, hq⟩ := h
  exact ⟨K.comap π, q.comp (π.subgroupComap K),
    hq.comp (π.subgroupComap_surjective K hp)⟩

theorem refl (G : Type*) [Group G] : IsGroupSection G G :=
  ⟨⊤, (⊤ : Subgroup G).subtype, fun g => ⟨⟨g, mem_top g⟩, rfl⟩⟩

theorem card_dvd (h : IsGroupSection S G) : Nat.card S ∣ Nat.card G := by
  obtain ⟨K, _, sur⟩ := h
  exact (card_dvd_of_surjective sur).trans K.card_subgroup_dvd_card

end IsGroupSection

variable {G : Type v} [Group G] [Finite G]

/-- Restriction to a normal subgroup preserves divisibility of indices. -/
theorem relIndex_dvd_index_of_normal_right (H N : Subgroup G) [N.Normal] :
    H.relIndex N ∣ H.index := by
  refine ⟨(H ⊔ N).index, ?_⟩
  have e : N.relIndex H * (H ⊔ N).index = N.index := by
    rw [← relIndex_sup_right H N, relIndex_mul_index le_sup_right]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < N.relIndex H from
    Nat.pos_of_ne_zero index_ne_zero_of_finite)
  calc
    _ = (N ⊓ H).index := index_inf.symm
    _ = H.relIndex N * N.index := by rw [inf_comm, index_inf]
    _ = _ := by rw [← e]; ac_rfl

/-- In every nonsolvable finite group a nonabelian simple section
inherits a solvable subgroup of index dividing each given solvable
subgroup index. -/
theorem exists_nonsolvable_simple_section (ns : ¬ Group.IsSolvable G) :
    ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ IsGroupSection S G ∧
      ∀ H : Subgroup G, Group.IsSolvable H → ∃ J : Subgroup S, Group.IsSolvable J ∧
        1 < J.index ∧ J.index ∣ H.index := by
  suffices step : ∀ n, ∀ (G : Type v) [Group G] [Finite G],
      Nat.card G = n → ¬ Group.IsSolvable G →
    ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
        ¬ IsMulCommutative S ∧ IsGroupSection S G ∧
        ∀ H : Subgroup G, Group.IsSolvable H → ∃ J : Subgroup S, Group.IsSolvable J ∧
          1 < J.index ∧ J.index ∣ H.index from step _ G rfl ns
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ eq ns
    subst n
    have nt : Nontrivial G := by
      by_contra hs
      let := not_nontrivial_iff_subsingleton.mp hs
      exact ns inferInstance
    by_cases ex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
    · obtain ⟨N, _, nb, nt⟩ := ex
      by_cases hn : Group.IsSolvable N
      · have nq : ¬ Group.IsSolvable (G ⧸ N) := fun _ => ns (isSolvable_of_subgroup_quotient N)
        have lt : Nat.card (G ⧸ N) < Nat.card G := by
          rw [← N.index_eq_card, ← N.index_mul_card]
          exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
            (Finite.one_lt_card_iff_nontrivial.mpr ((N.nontrivial_iff_ne_bot).mpr nb))
        obtain ⟨S, _, _, simple, nonab, sec, step⟩ := ih _ lt (G ⧸ N) rfl nq
        exact ⟨S, _, inferInstance, simple, nonab, sec.of_quotient (QuotientGroup.mk'_surjective N),
          fun H hH => by
            let π := QuotientGroup.mk' N
            obtain ⟨J, solv, pos, d⟩ := step (H.map π)
              (isSolvable_of_surjective (π.subgroupMap_surjective H))
            exact ⟨J, solv, pos, d.trans (H.index_map_dvd (QuotientGroup.mk'_surjective N))⟩⟩
      · have lt : Nat.card N < Nat.card G := by
          rw [← N.index_mul_card]
          exact lt_mul_of_one_lt_left Nat.card_pos (one_lt_index_of_ne_top nt)
        obtain ⟨S, _, _, simple, nonab, sec, step⟩ := ih _ lt N rfl hn
        exact ⟨S, _, inferInstance, simple, nonab, sec.of_subgroup N.subtype_injective,
          fun H hH => by
            obtain ⟨J, solv, pos, d⟩ := step (H.subgroupOf N)
              (isSolvable_of_isSolvable_injective
                (N.subtype.subgroupComap_injective H N.subtype_injective))
            exact ⟨J, solv, pos, d.trans (relIndex_dvd_index_of_normal_right H N)⟩⟩
    · let simple : IsSimpleGroup G := ⟨fun S h => by
        by_contra! bad
        exact ex ⟨S, h, bad.1, bad.2⟩⟩
      refine ⟨G, _, inferInstance, simple, fun comm => ns (Group.isSolvable_of_comm
        (isMulCommutative_iff.mp comm)), .refl G, fun H solv => ⟨H, solv, ?_, dvd_rfl⟩⟩
      apply one_lt_index_of_ne_top
      intro eq
      apply ns
      exact isSolvable_of_surjective (f := H.subtype)
        (fun g => ⟨⟨g, eq.symm ▸ mem_top g⟩, rfl⟩)

end CatLib
