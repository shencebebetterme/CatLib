/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:10:00 +08:00
-/
module

public import CatLib.GroupTheory.NonabelianSylow
public import CatLib.RepresentationTheory.Projective.MinimalRadical
public import CatLib.RepresentationTheory.Projective.HowlettIsaacs

/-! # The remaining normal p-group case of the central type problem

If the simple component admits the prime from Howlett–Isaacs 2.1, a
minimal counterexample has a nonnilpotent radical and a nonabelian
normal group at a *different* prime. The latter prime permits a solvable
subgroup of prime-power index in the very same simple component.
-/

public section
namespace CatLib.IsCentralType.MinimalCounterexample

open Subgroup
open scoped IsMulCommutative

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

/-- A nonnilpotent radical requires a nonabelian normal prime-power
subgroup in a minimal counterexample. -/
theorem nonabelian_normal_pgroup (m : MinimalCounterexample k G)
    (nn : ¬ Group.IsNilpotent (solvableRadical G)) :
    ∃ (P : Subgroup G) (q : ℕ), P.Normal ∧ q.Prime ∧ IsPGroup q P ∧ ¬ IsMulCommutative P := by
  by_contra none
  apply nn
  have ab := m.abelian_radical (by
    intro N normal nil
    by_contra nonab
    exact none (exists_nonabelian_normal_pgroup G N nonab))
  infer_instance

/-- Two possible obstructions, stated without assuming either input of
Howlett–Isaacs. In the second case every prime satisfying their test
divides the order of the radical but divides the order of no nilpotent
normal subgroup. -/
theorem exceptional_component_or_pgroup (m : MinimalCounterexample k G) :
    ∃ S : Subgroup (G ⧸ solvableRadical G), IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
      (¬ HasHowlettIsaacsPrime.{max u v} S ∨
        (¬ Group.IsNilpotent (solvableRadical G)) ∧
        ∃ (P : Subgroup G) (q : ℕ), P.Normal ∧ q.Prime ∧ IsPGroup q P ∧
          ¬ IsMulCommutative P ∧ ¬ SatisfiesCp S q ∧
          ∀ p : ℕ, p.Prime → p ∣ Nat.card S → SatisfiesCentralMp.{max u v} S p →
            SatisfiesCp S p → p ≠ q ∧ p ∣ Nat.card (solvableRadical G) ∧
              ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → ¬ p ∣ Nat.card N) := by
  obtain ⟨S, simple, nonab, props⟩ := m.component_primes
  refine ⟨S, simple, nonab, or_iff_not_imp_left.mpr fun available => ?_⟩
  have nn : ¬ Group.IsNilpotent (solvableRadical G) := by
    intro nil
    obtain ⟨p, prime, dvd, mp, cp⟩ := not_not.mp available
    obtain ⟨multiplier, index⟩ := props p prime
    exact index cp _ inferInstance nil (multiplier dvd mp)
  obtain ⟨P, q, normal, prime, pq, nab⟩ := m.nonabelian_normal_pgroup nn
  have ne : P ≠ ⊥ := by
    rintro rfl
    exact nab inferInstance
  have : Fact q.Prime := ⟨prime⟩
  obtain ⟨n, card⟩ := IsPGroup.iff_card.mp pq
  have pos : n ≠ 0 := by
    intro e
    rw [e, pow_zero] at card
    exact ne (Subgroup.card_eq_one.mp card)
  have fails : ¬ SatisfiesCp S q := fun cp =>
    (props q prime).2 cp P normal pq.isNilpotent (card ▸ dvd_pow_self q pos)
  refine ⟨nn, P, q, normal, prime, pq, nab, fails, fun p hp d mp cp => ?_⟩
  exact ⟨fun eq => fails (eq ▸ cp), (props p hp).1 d mp, (props p hp).2 cp⟩

end CatLib.IsCentralType.MinimalCounterexample
