/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:15:39 +08:00
-/
module

public import CatLib.GroupTheory.WielandtIndices
public import CatLib.GroupTheory.ThreePrimes
public import CatLib.RepresentationTheory.Projective.SectionPrimes

/-! # Three multiplier primes suffice for Howlett–Isaacs

Howlett–Isaacs, §2, uses Hall's criterion in the case of trivial Schur
multiplier. The three indices argument works as soon as three distinct
prime divisors pass the central extension test. In particular, in a
counterexample at least one simple section has a central extension with nontrivial derived kernel
at a prime for which solvable subgroups of prime power index are excluded.
-/

public section
namespace CatLib
open Subgroup

universe u v w
variable {S : Type v} [Group S] [Finite S] [IsSimpleGroup S]

theorem HasHowlettIsaacsPrime.of_three (nonab : ¬ IsMulCommutative S)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (dp : p ∣ Nat.card S) (dq : q ∣ Nat.card S) (dr : r ∣ Nat.card S)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (mp : SatisfiesCentralMp.{w} S p) (mq : SatisfiesCentralMp.{w} S q)
    (mr : SatisfiesCentralMp.{w} S r) : HasHowlettIsaacsPrime.{w} S := by
  rcases satisfiesCp_of_three nonab hp hq hr pq pr qr with cp | cq | cr
  · exact ⟨p,hp,dp,mp,cp⟩
  · exact ⟨q,hq,dq,mq,cq⟩
  · exact ⟨r,hr,dr,mr,cr⟩

/-- Burnside gives three prime divisors. Wielandt's argument rules
out a solvable subgroup of prime power index for at least one of them. -/
theorem exists_index_prime (nonab : ¬ IsMulCommutative S) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ SatisfiesCp S p := by
  obtain ⟨p,q,r,hp,hq,hr,dp,dq,dr,pq,pr,qr⟩ := exists_three_prime_divisors_of_simple nonab
  rcases satisfiesCp_of_three nonab hp hq hr pq pr qr with cp | cq | cr
  · exact ⟨p,hp,dp,cp⟩
  · exact ⟨q,hq,dq,cq⟩
  · exact ⟨r,hr,dr,cr⟩

/-- The trivial multiplier case of §2, in the central extension formulation. -/
theorem HasHowlettIsaacsPrime.of_trivial_multiplier (nonab : ¬ IsMulCommutative S)
    (triv : ∀ (H : Type w) [Group H] [Finite H] (q : H →* S), Function.Surjective q →
      q.ker ≤ center H → q.ker ⊓ commutator H = ⊥) : HasHowlettIsaacsPrime.{w} S := by
  obtain ⟨p,hp,dp,cp⟩ := exists_index_prime nonab
  refine ⟨p,hp,dp,?_,cp⟩
  intro H _ _ f sur cent
  rw [triv H f sur cent, card_bot]
  exact hp.not_dvd_one

/-- Three cyclic Sylow subgroups at distinct prime divisors are sufficient. -/
theorem HasHowlettIsaacsPrime.of_three_cyclic (nonab : ¬ IsMulCommutative S)
    {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (dp : p ∣ Nat.card S) (dq : q ∣ Nat.card S) (dr : r ∣ Nat.card S)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (P : Sylow p S) (Q : Sylow q S) (R : Sylow r S) [IsCyclic P] [IsCyclic Q] [IsCyclic R] :
    HasHowlettIsaacsPrime.{w} S :=
  of_three nonab hp.out hq.out hr.out dp dq dr pq pr qr
    (SatisfiesMp.of_cyclic P).central (SatisfiesMp.of_cyclic Q).central
    (SatisfiesMp.of_cyclic R).central

/-- Any counterexample would have a simple section with a central
extension whose kernel meets the derived group at an index prime. -/
theorem IsCentralType.exists_multiplier_obstruction {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] [Finite G] (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G) :
    ∃ (T : Type v) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T),
      ¬ IsMulCommutative T ∧ IsGroupSection T G ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card T ∧ SatisfiesCp T p ∧
      ∃ (H : Type (max u v)) (_ : Group H) (_ : Finite H) (q : H →* T),
        Function.Surjective q ∧ q.ker ≤ center H ∧
          p ∣ Nat.card (q.ker ⊓ commutator H : Subgroup H) := by
  obtain ⟨T,_,_,_,nonab,sec,fail⟩ := h.exists_section_without_prime ns
  obtain ⟨p,hp,dp,cp⟩ := exists_index_prime nonab
  refine ⟨T,inferInstance,inferInstance,inferInstance,nonab,sec,p,hp,dp,cp,?_⟩
  by_contra bad
  exact fail ⟨p,hp,dp,fun H _ _ q sur cent dvd => bad ⟨H,inferInstance,inferInstance,q,sur,cent,dvd⟩,cp⟩

end CatLib
