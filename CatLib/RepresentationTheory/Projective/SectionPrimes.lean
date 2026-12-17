/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:11:12 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CoprimeNormalizer

/-! # The Howlett–Isaacs prime test on sections of a given group

In EGNO 7.12.23 it suffices to check the prime theorem on the nonabelian
simple sections of the group under consideration. Minimize the order
among its nonsolvable sections of central type. Both reductions stay
inside this class of sections. The normalizer is a subgroup, and the
inertia group is a subgroup of a quotient.
-/

public section
namespace CatLib.IsCentralType

open Subgroup

universe u v
variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]

/-- A minimal counterexample among sections of G. The field remains
fixed under passage to subgroups and quotients. -/
private theorem minimal_section (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G) :
    ∃ (D : Type v) (_ : Group D) (_ : Finite D), IsGroupSection D G ∧
      IsCentralType k D ∧ ¬ Group.IsSolvable D ∧
      ∀ (T : Type v) [Group T] [Finite T], IsGroupSection T D →
        Nat.card T < Nat.card D → IsCentralType k T → Group.IsSolvable T := by
  classical
  let bad (n : ℕ) := ∃ (D : Type v) (_ : Group D) (_ : Finite D),
    Nat.card D = n ∧ IsGroupSection D G ∧ IsCentralType k D ∧ ¬ Group.IsSolvable D
  have ex : ∃ n, bad n := ⟨_, G, _, inferInstance, rfl, IsGroupSection.refl G, h, ns⟩
  obtain ⟨D, _, _, eq, sec, ct, non⟩ := Nat.find_spec ex
  refine ⟨D, _, inferInstance, sec, ct, non, ?_⟩
  intro T _ _ sub lt cent
  by_contra fail
  obtain ⟨I, π, onto⟩ := sec
  have tg := (sub.of_quotient onto).of_subgroup I.subtype_injective
  rw [eq] at lt
  exact Nat.find_min ex lt ⟨T, _, inferInstance, rfl, tg, cent, fail⟩

variable [IsAlgClosed k]

/-- The coprime normalizer is a proper supplement to a solvable normal
subgroup. Thus it is nonsolvable whenever the ambient group is. -/
private theorem smaller_normalizer (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G)
    (nn : ¬ Group.IsNilpotent (solvableRadical G)) :
    ∃ H : Subgroup G, Nat.card H < Nat.card G ∧ IsCentralType k H ∧ ¬ Group.IsSolvable H := by
  obtain ⟨M, F, p, n, normal, _, _, le, _, bad, prime, size⟩ :=
    exists_nonnilpotent_layer (solvableRadical G) nn
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨K, P, _, _, cop, pp, eq, nonnormal⟩ :=
    exists_normal_nilpotent_complement M F le bad size
  have : (K ⊔ P).Normal := eq.symm ▸ normal
  let H := normalizer (P : Set G)
  have proper : H < ⊤ := lt_top_iff_ne_top.mpr fun e => nonnormal (normalizer_eq_top_iff.mp e)
  refine ⟨H, ?_, h.normalizer_of_coprime K P cop pp, ?_⟩
  · simpa only [card_top] using card_lt_of_lt proper
  · intro solv
    have full := solvable_sup H K
    rw [show H ⊔ K = ⊤ from normalizer_sup_complement cop pp] at full
    exact ns (Group.isSolvable_of_surjective (MonoidHom.range_eq_top.mp (range_subtype ⊤)))

/-- Given a subnormal quotient satisfying Cₚ and a nontrivial normal
p-subgroup, the inertia group in the quotient is a smaller nonsolvable
section of central type. -/
private theorem smaller_inertia (h : IsCentralType k G) {p : ℕ} [prime : Fact p.Prime]
    (N : Subgroup G) [N.Normal] (ne : N ≠ ⊥) (pg : IsPGroup p N)
    {S : Type v} [Group S] {E : Subgroup G} (sub : E.IsSubnormal)
    (f : E →* S) (sur : Function.Surjective f) (cp : SatisfiesCp S p) :
    ∃ J : Subgroup (G ⧸ N), Nat.card J < Nat.card G ∧ IsCentralType k J ∧
      ¬ Group.IsSolvable J := by
  obtain ⟨J, d, ct, _, size, _⟩ := h.exists_inertia N
  refine ⟨J, ?_, ct, ?_⟩
  · apply (Nat.card_le_card_of_injective _ J.subtype_injective).trans_lt
    rw [← N.index_eq_card, ← N.index_mul_card]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (N.one_lt_card_iff_ne_bot.mpr ne)
  · intro solv
    have := pg.isNilpotent
    let π := QuotientGroup.mk' N
    have : Group.IsSolvable π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
    have := solvable_comap π J
    obtain ⟨a, card⟩ := pg.exists_card_eq
    have dvd : (J.comap π).index ∣ p ^ a := by
      rw [J.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
      exact ⟨d ^ 2, card.symm.trans size⟩
    exact not_satisfiesCp_of_subnormal_quotient _ prime.out dvd sub f sur cp

/-- A nonsolvable group of central type would have a nonabelian
simple section failing the prime theorem of Howlett and Isaacs. -/
theorem exists_section_without_prime (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G) :
    ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ IsGroupSection S G ∧ ¬ HasHowlettIsaacsPrime.{max u v} S := by
  obtain ⟨D, _, _, sec, ct, non, smaller⟩ := h.minimal_section ns
  have nil : Group.IsNilpotent (solvableRadical D) := by
    by_contra bad
    obtain ⟨H, lt, central, fail⟩ := ct.smaller_normalizer non bad
    exact fail (smaller H ((IsGroupSection.refl H).of_subgroup H.subtype_injective) lt central)
  obtain ⟨S, E, f, simple, nonab, sub, sur, ker, conj⟩ := exists_radical_section non
  have sd : IsGroupSection S D := ⟨E, f, sur⟩
  obtain ⟨I, π, onto⟩ := sec
  refine ⟨S, _, inferInstance, simple, nonab,
    (sd.of_quotient onto).of_subgroup I.subtype_injective, ?_⟩
  rintro ⟨p, prime, dvd, mp, cp⟩
  have : Fact p.Prime := ⟨prime⟩
  have : Group.IsPerfect S := Group.isPerfect_def.mpr
    ((inferInstance : (commutator S).Normal).eq_bot_or_eq_top.resolve_left
      (fun e => nonab ((commutator_eq_bot_iff S).mp e)))
  have d : p ∣ Nat.card (solvableRadical D) := by
    rw [← ker]
    exact Classical.byContradiction (ct.excludes_sylow_section E f sur conj mp.satisfiesMp dvd)
  let R := solvableRadical D
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := R)
  have : P.1.Characteristic := P.characteristic_of_normal inferInstance
  let N := P.1.map R.subtype
  have ne : N ≠ ⊥ := by
    rw [Ne, map_eq_bot_iff_of_injective _ R.subtype_injective]
    exact P.ne_bot_of_dvd_card d
  obtain ⟨J, lt, central, fail⟩ := ct.smaller_inertia N ne (P.2.map R.subtype) sub f sur cp
  have jd := ((IsGroupSection.refl J).of_subgroup J.subtype_injective).of_quotient
    (QuotientGroup.mk'_surjective N)
  exact fail (smaller J jd lt central)

/-- EGNO 7.12.23 with the prime test restricted to the nonabelian
simple sections of G. -/
theorem isSolvable_of_section_primes (h : IsCentralType k G)
    (test : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → IsGroupSection S G → HasHowlettIsaacsPrime.{max u v} S) :
    Group.IsSolvable G := by
  by_contra ns
  obtain ⟨S, _, _, _, nonab, sec, fail⟩ := h.exists_section_without_prime ns
  exact fail (test S nonab sec)

end CatLib.IsCentralType
