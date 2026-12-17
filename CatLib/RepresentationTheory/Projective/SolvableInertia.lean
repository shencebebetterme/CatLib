/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:37:32 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ConjugationSection
public import CatLib.RepresentationTheory.Projective.Inertia
public import Mathlib.GroupTheory.Nilpotent

/-! # Solvable inertia groups and simple sections

In a nonsolvable group of central type a nontrivial abelian normal
p-subgroup gives a
smaller nonsolvable group of central type or a nonabelian simple
section of the automorphism group of the p-subgroup. The section
has a solvable subgroup of index dividing the order of the p-subgroup.
-/

@[expose] public section
namespace CatLib

open Subgroup

universe v
variable {G S : Type v} [Group G] [Group S]

/-- The second obstruction in the reduction to simple groups. The simple
section is a section of the automorphism group of an abelian p-group.
Its solvable subgroup has p-power index bounded by that p-group order. -/
def HasSolvableIndexAction (S : Type v) [Group S] (m : ℕ) : Prop :=
  ∃ (A : Type v) (_ : Group A) (_ : Finite A) (J : Subgroup S) (p a : ℕ),
    IsMulCommutative A ∧ p.Prime ∧ IsPGroup p A ∧ IsGroupSection S (MulAut A) ∧
    Group.IsSolvable J ∧ 1 < J.index ∧ J.index = p^a ∧ J.index ∣ Nat.card A ∧
    Nat.card S * Nat.card A ∣ m

theorem HasSolvableIndexAction.of_dvd {m n : ℕ}
    (h : HasSolvableIndexAction S m) (d : m ∣ n) :
    HasSolvableIndexAction S n := by
  obtain ⟨A, _, _, J, p, a, ab, pr, grp, sec, sol, pos, eq, dvd, div⟩ := h
  exact ⟨A, _, inferInstance, J, p, a, ab, pr, grp, sec, sol, pos, eq, dvd, div.trans d⟩

namespace IsCentralType

variable {k : Type*} [Field k] [IsAlgClosed k] [Finite G]

/-- The reduction at a normal solvable subgroup. If the inertia quotient
is solvable, passage to a simple section still preserves the index
divisibility supplied by the projective Clifford correspondence. -/
theorem solvable_inertia_alternative (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    (∃ I : Subgroup (G ⧸ N), IsCentralType k I ∧ ¬ Group.IsSolvable I) ∨
      ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
        ¬ IsMulCommutative S ∧ IsGroupSection S (G ⧸ N) ∧ IsGroupSection S (MulAut N) ∧
        Nat.card S ∣ (MulAut.conj (G := N)).range.index ∧
        ∃ J : Subgroup S, Group.IsSolvable J ∧ 1 < J.index ∧ J.index ∣ Nat.card N := by
  obtain ⟨I, d, c, _, eq, _, derived⟩ := h.exists_inertia N
  by_cases sol : Group.IsSolvable I
  · let := ProjectiveRep.solvable_centralizer_of_inertia N I derived
    obtain ⟨S, _, _, simple, nonab, sec, act, out, step⟩ :=
      ProjectiveRep.simple_section_of_conjugation ns N
    obtain ⟨J, sj, pos, dvd⟩ := step I sol
    exact .inr ⟨S, _, inferInstance, simple, nonab, sec, act, out, J, sj, pos, dvd.trans ⟨d^2, eq⟩⟩
  · exact .inl ⟨I, c, sol⟩

/-- The abelian normal p-subgroup case of the solvability reduction, keeping
the quantitative bound on the index. -/
theorem pgroup_inertia_alternative (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (ne : N ≠ ⊥) {p : ℕ} [hp : Fact p.Prime]
    (hn : IsPGroup p N) :
    (∃ I : Subgroup (G ⧸ N), IsCentralType k I ∧ ¬ Group.IsSolvable I ∧
      Nat.card I < Nat.card G) ∨
      ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
        ¬ IsMulCommutative S ∧ IsGroupSection S G ∧
        HasSolvableIndexAction S (Nat.card G) := by
  let := hn.isNilpotent
  rcases h.solvable_inertia_alternative ns N with ⟨I, c, ni⟩ | ⟨S, _, _, simple, nonab,
    sec, act, _, J, sj, pos, dvd⟩
  · refine .inl ⟨I, c, ni, (Nat.card_le_card_of_injective _ I.subtype_injective).trans_lt ?_⟩
    rw [← N.index_eq_card, ← N.index_mul_card]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (Finite.one_lt_card_iff_nontrivial.mpr (N.nontrivial_iff_ne_bot.mpr ne))
  · obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hn
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd.trans (dvd_of_eq hr))
    refine .inr ⟨S, _, inferInstance, simple, nonab,
      sec.of_quotient (QuotientGroup.mk'_surjective N), N, _, inferInstance, J, p, a,
      inferInstance, hp.out, hn, act, sj, pos, ha, dvd, ?_⟩
    rw [← N.index_mul_card]
    exact mul_dvd_mul sec.card_dvd dvd_rfl

end IsCentralType
end CatLib
