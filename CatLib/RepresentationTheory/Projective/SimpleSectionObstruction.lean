/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:33:19 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ThreeMultiplierPrimes
public import CatLib.RepresentationTheory.Projective.PSLThreePrime
public import CatLib.RepresentationTheory.Projective.SymplecticRankTwo
public import CatLib.RepresentationTheory.Projective.UnitaryThreePrime

/-! # Simple sections still to exclude in EGNO 7.12.23

A section without a Howlett–Isaacs prime has at most two prime divisors
outside the Schur multiplier. More precisely, outside a single pair,
every prime divisor passes the index test but occurs in the intersection
of a central kernel with a derived subgroup. The section also avoids the
known families, and a prime occurring to the first power can only be
the largest prime divisor. All exclusions concern the same section.
-/

@[expose] public section
namespace CatLib
open Subgroup Matrix
open scoped MatrixGroups

universe u v w
variable {S : Type v} [Group S] [Finite S] [IsSimpleGroup S]

/-- Choose two distinct prime divisors accounting for all possible
failures of the solvable index test. -/
theorem exists_index_exception_pair (nonab : ¬ IsMulCommutative S) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ∣ Nat.card S ∧ b ∣ Nat.card S ∧ a ≠ b ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card S → p ≠ a → p ≠ b → SatisfiesCp S p := by
  obtain ⟨i,j,_,hi,hj,_,di,dj,_,ij,_⟩ := exists_three_prime_divisors_of_simple nonab
  by_cases all : ∀ p : ℕ, p.Prime → p ∣ Nat.card S → SatisfiesCp S p
  · exact ⟨i,j,hi,hj,di,dj,ij,fun p hp dp _ _ => all p hp dp⟩
  push Not at all
  obtain ⟨a,ha,da,bad⟩ := all
  by_cases one : ∀ p : ℕ, p.Prime → p ∣ Nat.card S → p ≠ a → SatisfiesCp S p
  · by_cases e : i = a
    · exact ⟨a,j,ha,hj,da,dj,e ▸ ij,fun p hp dp ne _ => one p hp dp ne⟩
    exact ⟨a,i,ha,hi,da,di,Ne.symm e,fun p hp dp ne _ => one p hp dp ne⟩
  push Not at one
  obtain ⟨b,hb,db,ba,fail⟩ := one
  exact ⟨a,b,ha,hb,da,db,ba.symm,fun p hp _ pa pb =>
    ((satisfiesCp_of_three nonab ha hb hp ba.symm pa.symm pb.symm).resolve_left bad).resolve_left fail⟩

/-- Necessary conditions for a simple section in a counterexample.
The parameter w controls the universe of finite central extensions. -/
structure SimpleSectionObstruction (S : Type v) [Group S] : Prop where
  nonabelian : ¬ IsMulCommutative S
  table : Nat.card S ∉ howlettIsaacsTable.map Prod.fst
  factorial : ∀ p : ℕ, p.Prime → p ∣ Nat.card S → ¬ p^2 ∣ Nat.card S →
    Nat.card S ∣ p.factorial / 2
  largest : ∀ p r : ℕ, p.Prime → p ∣ Nat.card S → r.Prime → r ∣ Nat.card S →
    p < r → p^2 ∣ Nat.card S
  alternating : ∀ n : ℕ, 5 ≤ n → 2 * Nat.card S ≠ n.factorial
  linear : ∀ (F : Type v) [Field F] [Finite F] (n : ℕ),
    (3 ≤ n ∨ n = 2 ∧ 4 ≤ Nat.card F) → IsEmpty (S ≃* PSL(n,F))
  symplectic : ∀ (F : Type v) [Field F] [Finite F] (n : ℕ),
    (3 ≤ n ∨ n = 2 ∧ 2 < Nat.card F) → IsEmpty (S ≃* ProjectiveSymplecticGroup (Fin n) F)
  unitary : ∀ (F : Type v) [Field F] [Finite F] [StarRing F] (n : ℕ),
    (∃ x : F, star x ≠ x) → 3 ≤ n → IsEmpty (S ≃* ProjectiveSpecialUnitaryGroup (Fin n) F)
  extensions : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ∣ Nat.card S ∧ b ∣ Nat.card S ∧ a ≠ b ∧
    ∀ p : ℕ, p.Prime → p ∣ Nat.card S → p ≠ a → p ≠ b →
      SatisfiesCp S p ∧ (∀ P : Sylow p S, ¬ IsCyclic P) ∧
      ∃ (H : Type w) (_ : Group H) (_ : Finite H) (q : H →* S),
        Function.Surjective q ∧ q.ker ≤ center H ∧ p ∣ Nat.card (q.ker ⊓ commutator H : Subgroup H)

theorem simpleSectionObstruction_of_no_prime (nonab : ¬ IsMulCommutative S)
    (no : ¬ HasHowlettIsaacsPrime.{w} S) : SimpleSectionObstruction.{v,w} S := by
  open HasHowlettIsaacsPrime in
    refine ⟨nonab, fun ht => no (of_table nonab ht),
      fun p hp dp sq => Classical.byContradiction fun fac => no (of_factorial nonab hp dp sq fac),
      ?_, fun n hn e => no (of_alternating_order nonab hn e),
      fun F _ _ n h => ⟨fun f => no (of_mulEquiv f (psl F h))⟩,
      fun F _ _ n h => ⟨fun f => no (of_mulEquiv f (psp F h))⟩,
      fun F _ _ _ n star hn => ⟨fun f => no (of_psu nonab star hn f)⟩, ?_⟩
  · intro p r hp dp hr dr lt
    by_contra sq
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨mp,cp⟩ := howlettIsaacs_of_larger_prime.{w} nonab hp sq hr dr lt
    exact no ⟨p,hp,dp,mp.central,cp⟩
  · obtain ⟨a,b,ha,hb,da,db,ab,test⟩ := exists_index_exception_pair nonab
    refine ⟨a,b,ha,hb,da,db,ab,fun p hp dp pa pb => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have cp := test p hp dp pa pb
    refine ⟨cp,fun P cyc => no (HasHowlettIsaacsPrime.of_cyclic P dp cp), ?_⟩
    by_contra bad
    exact no ⟨p,hp,dp,fun H _ _ q sur cent dvd =>
      bad ⟨H,inferInstance,inferInstance,q,sur,cent,dvd⟩,cp⟩

namespace IsCentralType

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

theorem exists_obstructed_section (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G) :
    ∃ (T : Type v) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T),
      IsGroupSection T G ∧ SimpleSectionObstruction.{v,max u v} T := by
  obtain ⟨T,_,_,_,nonab,sec,no⟩ := h.exists_section_without_prime ns
  exact ⟨T,inferInstance,inferInstance,inferInstance,sec,simpleSectionObstruction_of_no_prime nonab no⟩

/-- The only input needed here is the prime test on sections satisfying
all the remaining restrictions. -/
theorem isSolvable_of_remaining_sections (h : IsCentralType k G)
    (test : ∀ (T : Type v) [Group T] [Finite T] [IsSimpleGroup T], IsGroupSection T G →
      SimpleSectionObstruction.{v,max u v} T → HasHowlettIsaacsPrime.{max u v} T) :
    Group.IsSolvable G := by
  apply h.isSolvable_of_section_primes
  intro T _ _ _ nonab sec
  by_contra no
  exact no (test T sec (simpleSectionObstruction_of_no_prime nonab no))

end IsCentralType
end CatLib
