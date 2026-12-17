/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:53:22 +08:00
-/
module

public import CatLib.GroupTheory.RadicalSection
public import CatLib.GroupTheory.CentralMultiplier
public import CatLib.RepresentationTheory.Projective.CyclicSylowSection
public import CatLib.RepresentationTheory.Projective.MinimalCounterexample

/-! # Reduction of EGNO 7.12.23 to two inputs of Howlett and Isaacs

This follows R. B. Howlett and I. M. Isaacs, *On groups of central type*,
Math. Z. 179 (1982), 555–569, Theorem 7.3. We use two explicit inputs.

* A special case of Theorem 6.1 supplies a proper supplement of central
  type to a nonnilpotent solvable radical.
* Theorem 2.1 supplies, for each nonabelian finite simple group, a prime
  satisfying Cₚ and the central extension form of Mₚ.

Step 2 applies to the preimage of a single simple component modulo the
radical. This avoids a product formula for Schur multipliers in Step 3.
The reduction does not assume solvability of any group of central type.
-/

@[expose] public section
namespace CatLib

open Subgroup

universe w u v

/-- The two local properties used in Howlett–Isaacs 2.1. The multiplier
condition is stated on finite central extensions of the simple group. -/
def HasHowlettIsaacsPrime (S : Type v) [Group S] : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ SatisfiesCentralMp.{w} S p ∧ SatisfiesCp S p

/-- The radical supplement consequence of Howlett–Isaacs 6.1. -/
def HasRadicalSupplements (k : Type u) [Field k] : Prop :=
  ∀ (D : Type v) [Group D] [Finite D], IsCentralType k D →
    ¬ Group.IsNilpotent (solvableRadical D) →
    ∃ I : Subgroup D, IsCentralType k I ∧ I ≠ ⊤ ∧ I ⊔ solvableRadical D = ⊤

/-- The cyclic Sylow case of the multiplier test. -/
theorem HasHowlettIsaacsPrime.of_cyclic {S : Type v} [Group S] {p : ℕ}
    [hp : Fact p.Prime] (P : Sylow p S) [IsCyclic P]
    (d : p ∣ Nat.card S) (cp : SatisfiesCp S p) : HasHowlettIsaacsPrime.{w} S :=
  ⟨p, hp.out, d, (SatisfiesMp.of_cyclic P).central, cp⟩

namespace IsCentralType

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]

namespace MinimalCounterexample

/-- A proper supplement to the radical in a minimal counterexample
cannot itself be of central type. -/
theorem not_centralType_supplement (m : MinimalCounterexample k G)
    (I : Subgroup G) (ne : I ≠ ⊤) (top : I ⊔ solvableRadical G = ⊤) :
    ¬ IsCentralType k I := by
  intro c
  have lt : Nat.card I < Nat.card G := by
    rw [← I.index_mul_card]
    exact lt_mul_of_one_lt_left Nat.card_pos (one_lt_index_of_ne_top ne)
  let := m.smaller I lt c
  let R := solvableRadical G
  let π := QuotientGroup.mk' R
  have onto : Function.Surjective (π.comp I.subtype) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
    apply comap_injective (QuotientGroup.mk'_surjective R)
    rw [comap_map_eq, QuotientGroup.ker_mk', comap_top]
    exact top
  let := Group.isSolvable_of_surjective onto
  exact m.nonsolvable (Group.isSolvable_of_subgroup_quotient R)

/-- Step 1. A proper supplement of central type would already have
solvable image equal to the quotient by the solvable radical. -/
theorem nilpotent_radical (m : MinimalCounterexample k G)
    (supp : HasRadicalSupplements.{u, v} k) : Group.IsNilpotent (solvableRadical G) := by
  by_contra nn
  obtain ⟨I, c, ne, top⟩ := supp G m.central nn
  exact m.not_centralType_supplement I ne top c

variable [IsAlgClosed k]

/-- The multiplier test forces a prime of the simple component to
divide the radical. The index test excludes normal p-subgroups at
that same prime. This isolates the conflict used in Steps 2 and 3. -/
theorem component_primes (m : MinimalCounterexample k G) :
    ∃ S : Subgroup (G ⧸ solvableRadical G), IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ ∀ p : ℕ, p.Prime →
        (p ∣ Nat.card S → SatisfiesCentralMp.{max u v} S p → p ∣ Nat.card (solvableRadical G)) ∧
        (SatisfiesCp S p → ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N →
          ¬ p ∣ Nat.card N) := by
  obtain ⟨S, E, f, simple, nonab, sub, sur, size, conj⟩ := exists_radical_section m.nonsolvable
  refine ⟨S, simple, nonab, fun p prime => ?_⟩
  let : Fact p.Prime := ⟨prime⟩
  let : Group.IsPerfect S := Group.isPerfect_def.mpr
    ((inferInstance : (commutator S).Normal).eq_bot_or_eq_top.resolve_left
      (fun eq => nonab ((commutator_eq_bot_iff S).mp eq)))
  constructor
  · intro dvd mp
    rw [← size]
    exact Classical.byContradiction (m.central.excludes_sylow_section E f sur conj mp.satisfiesMp dvd)
  · intro cp N _ _ d
    exact m.not_satisfiesCp N d sub f sur cp

/-- Step 3. A minimal counterexample with nilpotent radical has a
nonabelian simple component modulo its radical for which no prime
satisfies both local properties. -/
theorem exceptional_component (m : MinimalCounterexample k G)
    [Group.IsNilpotent (solvableRadical G)] :
    ∃ S : Subgroup (G ⧸ solvableRadical G), IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ ¬ HasHowlettIsaacsPrime.{max u v} S := by
  obtain ⟨S, simple, nonab, props⟩ := m.component_primes
  refine ⟨S, simple, nonab, ?_⟩
  rintro ⟨p, prime, dvd, mp, cp⟩
  obtain ⟨multiplier, index⟩ := props p prime
  exact index cp _ inferInstance inferInstance (multiplier dvd mp)

end MinimalCounterexample

/-- Howlett–Isaacs 7.3 in the central quotient convention, conditional
on the indicated radical supplement and simple group inputs. -/
theorem isSolvable_of_howlett_isaacs [IsAlgClosed k] (h : IsCentralType k G)
    (supp : HasRadicalSupplements.{u, v} k)
    (prime : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → HasHowlettIsaacsPrime.{max u v} S) :
    Group.IsSolvable G := by
  by_contra ns
  obtain ⟨D, _, _, m⟩ := h.exists_minimal_counterexample ns
  let := m.nilpotent_radical supp
  obtain ⟨S, _, nonab, fail⟩ := m.exceptional_component
  exact fail (prime S nonab)

end IsCentralType
end CatLib
