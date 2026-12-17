/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:42:01 +08:00
-/
module

public import CatLib.GroupTheory.MinimalNormalComponent
public import CatLib.RepresentationTheory.Projective.CyclicComponent
public import CatLib.RepresentationTheory.Projective.SolvableInertia

/-! # A classification-free solvability criterion for groups of central type

The two tests use only finite group theory on nonabelian simple sections.
A simple component must pass a Hall subgroup test. An abelian minimal
normal subgroup leads by Clifford reduction to a smaller group of central
type or to a solvable subgroup of prime power index in a simple section
of an automorphism group. This follows the strategy of Liebler and
Yellen, *In search of nonsolvable groups of central type*, Pacific J.
Math. 82 (1979), §2.

The alternatives are necessary conditions for a counterexample. The
classification and exclusion of the remaining simple group cases is
a separate step in the Howlett–Isaacs theorem (EGNO 7.12.23).
-/

@[expose] public section
namespace CatLib

open Subgroup

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

/-- An abelian Hall subgroup of order prime to the outer automorphism
group order rules out a simple component if its order is nonsquare or
if the subgroup is nontrivial cyclic. -/
def HasHallObstruction (S : Type*) [Group S] : Prop :=
  ∃ P : Subgroup S, IsMulCommutative P ∧ Nat.Coprime (Nat.card P) P.index ∧
    Nat.Coprime (Nat.card P) (MulAut.conj (G := S)).range.index ∧
    (¬ IsSquare (Nat.card P) ∨ (IsCyclic P ∧ P ≠ ⊥))

namespace IsCentralType

/-- The Hall obstruction excludes any nonabelian simple component
whose distinct conjugates are disjoint. -/
theorem excludes_hall_component (h : IsCentralType k G)
    (E : Subgroup G) [IsSimpleGroup E] (nonab : ¬ IsMulCommutative E)
    (conj : ∀ y : G, E.map (MulAut.conj y) = E ∨ Disjoint E (E.map (MulAut.conj y))) :
    ¬ HasHallObstruction E := by
  let : Group.IsPerfect E := Group.isPerfect_def.mpr
    ((inferInstance : (commutator E).Normal).eq_bot_or_eq_top.resolve_left
      (fun eq => nonab ((commutator_eq_bot_iff E).mp eq)))
  rintro ⟨P, _, cop, out, nonsquare | ⟨cyc, ne⟩⟩
  · exact nonsquare (h.abelian_hall_component E conj P cop out).card_isSquare
  · exact h.excludes_cyclic_component E conj P ne cop out

/-- Every hypothetical nonsolvable group of central type has a
nonabelian simple section either without the Hall obstruction or with a
solvable subgroup of prime power index coming from an abelian p-group.
The divisibility bound records the order of the original group. -/
theorem exists_exceptional_simple_section (h : IsCentralType k G)
    (ns : ¬ Group.IsSolvable G) :
    ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ IsGroupSection S G ∧
      (¬ HasHallObstruction S ∨ HasSolvableIndexAction S (Nat.card G)) := by
  suffices step : ∀ n, ∀ (G : Type v) [Group G] [Finite G], Nat.card G = n →
      IsCentralType k G → ¬ Group.IsSolvable G →
      ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
        ¬ IsMulCommutative S ∧ IsGroupSection S G ∧
        (¬ HasHallObstruction S ∨ HasSolvableIndexAction S (Nat.card G)) from
    step _ G rfl h ns
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ eq h ns
    subst n
    have nt : Nontrivial G := by
      by_contra hs
      let := not_nontrivial_iff_subsingleton.mp hs
      exact ns inferInstance
    rcases exists_component_or_normal_pgroup G with
      ⟨E, simple, nonab, conj⟩ | ⟨N, p, _, ne, prime, grp, _⟩
    · exact ⟨E, _, inferInstance, simple, nonab,
        (IsGroupSection.refl E).of_subgroup E.subtype_injective,
        .inl (h.excludes_hall_component E nonab conj)⟩
    · let : Fact p.Prime := ⟨prime⟩
      rcases h.pgroup_inertia_alternative ns N ne grp with ⟨I, c, ni, lt⟩ |
        ⟨S, _, _, simple, nonab, sec, act⟩
      · obtain ⟨S, _, _, simple, nonab, sec, test⟩ := ih _ lt I rfl c ni
        have dvd : Nat.card I ∣ Nat.card G :=
          I.card_subgroup_dvd_card.trans N.index_dvd_card
        exact ⟨S, _, inferInstance, simple, nonab,
          (sec.of_subgroup I.subtype_injective).of_quotient (QuotientGroup.mk'_surjective N),
          test.imp_right (fun act => act.of_dvd dvd)⟩
      · exact ⟨S, _, inferInstance, simple, nonab, sec, .inr act⟩

/-- Solvability for groups of central type whose nonabelian simple
sections have the Hall obstruction and fail the prime power action test.
Neither test involves projective representations or central type. -/
theorem isSolvable_of_simple_sections (h : IsCentralType k G)
    (test : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → IsGroupSection S G →
      HasHallObstruction S ∧ ¬ HasSolvableIndexAction S (Nat.card G)) :
    Group.IsSolvable G := by
  by_contra ns
  obtain ⟨S, _, _, _, nonab, sec, bad⟩ := h.exists_exceptional_simple_section ns
  obtain ⟨hall, noact⟩ := test S nonab sec
  exact bad.elim (fun nh => nh hall) noact

end IsCentralType
end CatLib
