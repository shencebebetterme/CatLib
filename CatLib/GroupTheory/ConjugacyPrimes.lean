/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:55:35 +08:00
-/
module

public import CatLib.GroupTheory.TwoPrimeSolvable
public import Mathlib.GroupTheory.Sylow

/-! # Solvability from conjugacy class sizes on the derived subgroup

If a prime misses every conjugacy class size, each element centralizes
some Sylow subgroup at that prime. Counting fixed points on the transitive
Sylow set shows that this Sylow subgroup is unique and hence central.
-/

@[expose] public section
namespace CatLib.ConjugacyPrimes
open Subgroup MulAction
open scoped Classical
variable {G : Type*} [Group G] [Finite G]

/-- A transitive finite action without derangements is trivial. -/
theorem subsingleton_of_fixed {X : Type*} [Finite X] [MulAction G X] [IsPretransitive G X]
    (h : ∀ g : G, ∃ x : X, g • x = x) : Subsingleton X := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (orbitRel.Quotient G X)
  let (g : G) := Fintype.ofFinite (fixedBy X g)
  let : Subsingleton (orbitRel.Quotient G X) :=
    (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  let : Nonempty X := ⟨(h 1).choose⟩
  have eq := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [Fintype.card_eq_one_iff.mpr ⟨Quotient.mk (orbitRel G X) (h 1).choose,fun _ => Subsingleton.elim _ _⟩,
    one_mul] at eq
  by_contra! nt
  have lt : (∑ _ : G, 1 : ℕ) < ∑ g : G, Fintype.card (fixedBy X g) := by
    apply Finset.sum_lt_sum
    · intro g _
      obtain ⟨x,hx⟩ := h g
      exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
    refine ⟨1,Finset.mem_univ _,?_⟩
    have a : Nat.card (fixedBy X (1 : G)) = Nat.card X := by
      rw [fixedBy_one_eq_univ]
      exact Nat.card_congr (Equiv.Set.univ X)
    rw [← Nat.card_eq_fintype_card,a]
    exact Finite.one_lt_card
  rw [eq] at lt
  simp at lt

theorem central_sylow {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ x : G, ¬ p ∣ (centralizer {x}).index) (P : Sylow p G) :
    P.1 ≤ center G := by
  have ex (x : G) : ∃ Q : Sylow p G, Q.1 ≤ centralizer {x} := by
    let H := centralizer {x}
    obtain ⟨T⟩ := Sylow.nonempty (G := H) (p := p)
    have idx : ¬ p ∣ (T.1.map H.subtype).index := by
      rw [index_map_subtype,hp.out.dvd_mul]
      exact not_or.mpr ⟨T.not_dvd_index,h x⟩
    exact ⟨(T.2.map H.subtype).toSylow idx,by
      rintro _ ⟨y,_,rfl⟩
      exact y.property⟩
  have : Subsingleton (Sylow p G) := by
    apply subsingleton_of_fixed (G := G)
    intro x
    obtain ⟨Q,hq⟩ := ex x
    exact ⟨Q,Sylow.smul_eq_iff_mem_normalizer.mpr
      (centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun y hy =>
        mem_centralizer_singleton_iff.mp (hq hy)))⟩
  intro z hz
  apply mem_center_iff.mpr
  intro x
  obtain ⟨Q,hq⟩ := ex x
  rw [Subsingleton.elim Q P] at hq
  exact (mem_centralizer_singleton_iff.mp (hq hz)).symm

theorem center_support {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : G, (centralizer {x}).index ∣ n) :
    (center G).index ∣ n ^ (center G).index := by
  apply (Nat.dvd_pow_self_iff index_ne_zero_of_finite hn).mpr
  intro p hp
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨prime,?_,hn⟩
  by_contra miss
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨P⟩ := Sylow.nonempty (G := G) (p := p)
  exact P.not_dvd_index (dvd.trans (index_dvd_of_le
    (central_sylow (fun x a => miss (a.trans (h x))) P)))

/-- Passing to a normal subgroup preserves class-size divisibility. -/
theorem class_dvd (H : Subgroup G) [H.Normal] (x : H) :
    (centralizer {x}).index ∣ (centralizer {x.val}).index := by
  let K := centralizer {x.val}
  have eq : centralizer {x} = K.subgroupOf H := by
    ext y
    rw [mem_centralizer_singleton_iff,mem_subgroupOf,mem_centralizer_singleton_iff]
    exact Subtype.ext_iff
  rw [eq]
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < H.index from Nat.pos_of_ne_zero index_ne_zero_of_finite)
  change K.relIndex H * H.index ∣ K.index * H.index
  rw [← index_inf,inf_comm,index_inf]
  exact mul_dvd_mul (relIndex_dvd_index_of_normal H K) (dvd_refl _) |>.trans
    (by rw [mul_comm])

/-- Only the conjugacy classes of elements of the derived subgroup
need be tested. -/
theorem solvable {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : ∀ x ∈ commutator G, (centralizer {x}).index ∣ p^a*q^b) :
    Group.IsSolvable G := by
  apply Group.isSolvable_commutator_iff.mp
  let K := commutator G
  have dvd := center_support (G := K) (n := p^a*q^b)
    (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
    (fun x => (class_dvd K x).trans (h x x.property))
  rw [mul_pow,← pow_mul,← pow_mul,index_eq_card] at dvd
  let := FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers hp hq _ dvd
  exact Group.isSolvable_of_subgroup_quotient (center K)

end CatLib.ConjugacyPrimes
