/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:46:55 +08:00
-/
module
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Transfer in central extensions of sections with a cyclic Sylow subgroup

The cyclic Sylow case of the Schur multiplier obstruction used by
Howlett and Isaacs, *On groups of central type*, §§2 and 7. In a group
with an abelian Sylow p-subgroup the derived subgroup has no nontrivial
central p-element. Transfer proves the required assertion directly.
-/

open Subgroup

namespace CatLib.CyclicSylow

variable {H S : Type*} [Group H] [Finite H] [Group S] {p : ℕ} [Fact p.Prime]

omit [Finite H] in
/-- A p-element in a finite subgroup of order prime to p is trivial. -/
public theorem eq_one_of_coprime {U : Subgroup H} [Finite U] (cop : ¬ p ∣ Nat.card U)
    {x : H} (hx : x ∈ U) {a : ℕ} (pow : x ^ p ^ a = 1) : x = 1 := by
  have h : orderOf x ∣ Nat.card U := orderOf_dvd_of_pow_eq_one (by
    exact congrArg U.subtype (pow_card_eq_one' (x := (⟨x,hx⟩ : U))))
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr cop).pow_left a)
    (orderOf_dvd_of_pow_eq_one pow) h)

/-- A Sylow subgroup above a cyclic Sylow subgroup is abelian if the
p-elements of the kernel are central. -/
public theorem exists_abelian_lift (f : H →* S) (sur : Function.Surjective f)
    (P : Sylow p S) [IsCyclic P]
    (cent : ∀ x : H, f x = 1 → ∀ a : ℕ, x ^ p ^ a = 1 → x ∈ center H) :
    ∃ Q : Sylow p H, IsMulCommutative Q := by
  obtain ⟨Q, e⟩ := Sylow.mapSurjective_surjective sur p P
  have m : Q.1.map f = P.1 := by rw [← Sylow.coe_mapSurjective sur, e]
  let g : Q →* P := (f.comp Q.1.subtype).codRestrict P.1 fun x =>
    m.le (mem_map_of_mem f x.property)
  refine ⟨Q, g.isMulCommutative_of_isCyclic_of_ker_le_center ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := Q.2 x
  have h : (x : H) ∈ center H := cent x (congrArg P.1.subtype (MonoidHom.mem_ker.mp hx))
    a (congrArg Q.1.subtype ha)
  exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp h y)

open scoped IsMulCommutative in
/-- Transfer to an abelian Sylow subgroup takes a central element to
its index power, and kills every element of the derived subgroup. -/
public theorem eq_one_of_mem_derived_center (Q : Sylow p H) [IsMulCommutative Q]
    {x : H} (hx : x ∈ _root_.commutator H) (hz : x ∈ center H)
    {a : ℕ} (pow : x ^ p ^ a = 1) : x = 1 := by
  have ht := Abelianization.commutator_subset_ker
    (MonoidHom.transfer (MonoidHom.id Q.1)) hx
  have key (n : ℕ) (g : H) (_ : g⁻¹ * x ^ n * g ∈ Q.1) : g⁻¹ * x ^ n * g = x ^ n := by
    rw [mem_center_iff.mp ((center H).pow_mem hz n) g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_pow _ _ key] at ht
  have hp : x ^ Q.1.index = 1 := congrArg Q.1.subtype ht
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr Q.not_dvd_index).pow_left a)
    (orderOf_dvd_of_pow_eq_one pow) (orderOf_dvd_of_pow_eq_one hp))

/-- If a perfect quotient has order divisible by p then a p-element
in the derived subgroup has nontrivial image in that quotient. -/
public theorem exists_derived_lift [Group.IsPerfect S] [Finite S] (f : H →* S)
    (sur : Function.Surjective f) (P : Sylow p S) (d : p ∣ Nat.card S) :
    ∃ x : H, x ∈ _root_.commutator H ∧ f x ≠ 1 ∧ ∃ a : ℕ, x ^ p ^ a = 1 := by
  let D := _root_.commutator H
  let q := f.comp D.subtype
  have onto : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
    change map f ⁅(⊤ : Subgroup H), ⊤⁆ = ⊤
    rw [map_commutator, map_top_of_surjective f sur]
    exact Group.IsPerfect.commutator_eq_top
  obtain ⟨Q, e⟩ := Sylow.mapSurjective_surjective onto p P
  have m : Q.1.map q = P.1 := by rw [← Sylow.coe_mapSurjective onto, e]
  have : Nontrivial P := P.1.bot_or_nontrivial.resolve_left (P.ne_bot_of_dvd_card d)
  obtain ⟨s, ns⟩ := exists_ne (1 : P)
  obtain ⟨x, hx, he⟩ := m.ge s.property
  have non : q x ≠ 1 := fun e => ns (Subtype.ext (he.symm.trans e))
  obtain ⟨a, ha⟩ := Q.2 (⟨x,hx⟩ : Q)
  exact ⟨x, x.2, non, a, congrArg (D.subtype.comp Q.1.subtype) ha⟩

end CatLib.CyclicSylow

namespace CatLib

universe w v

/-- The extension form of the multiplier obstruction used in
Howlett–Isaacs, Theorem 7.3. It tests only the p-elements of the kernel
and the derived group. The ambient group may be larger than the quotient. -/
@[expose] public def SatisfiesMp (S : Type v) [Group S] (p : ℕ) : Prop :=
  ∀ (H : Type w) [Group H] [Finite H] (q : H →* S), Function.Surjective q →
    (∀ z : H, q z = 1 → ∀ n : ℕ, z ^ p ^ n = 1 → z ∈ center H) →
    ∀ x : H, x ∈ _root_.commutator H → q x = 1 → ∀ n : ℕ, x ^ p ^ n = 1 → x = 1

namespace SatisfiesMp

variable {S : Type v} [Group S] {p : ℕ}

/-- The cyclic Sylow case of the multiplier obstruction, proved
directly by transfer to an abelian Sylow subgroup upstairs. -/
public theorem of_cyclic [Fact p.Prime] (P : Sylow p S) [IsCyclic P] :
    SatisfiesMp.{w} S p := by
  intro H _ _ q sur cent x hx hq n pow
  obtain ⟨Q, _⟩ := CyclicSylow.exists_abelian_lift q sur P cent
  exact CyclicSylow.eq_one_of_mem_derived_center Q hx (cent x hq n pow) pow

/-- An automorphism cannot move a derived p-element by a central
element of the kernel when Mₚ holds. -/
public theorem fixed_of_discrepancy (mp : SatisfiesMp.{w} S p)
    {H : Type w} [Group H] [Finite H] (q : H →* S) (sur : Function.Surjective q)
    (cent : ∀ z : H, q z = 1 → ∀ n : ℕ, z ^ p ^ n = 1 → z ∈ center H)
    {x : H} (hx : x ∈ _root_.commutator H) {a : ℕ} (pow : x ^ p ^ a = 1)
    (b : MulAut H) (eq : q (b x * x⁻¹) = 1) (hz : b x * x⁻¹ ∈ center H) : b x = x := by
  have hd := (_root_.commutator H).mul_mem
    (show b x ∈ _root_.commutator H from characteristic_iff_le_comap.mp inferInstance b hx)
    ((_root_.commutator H).inv_mem hx)
  have c : Commute (b x * x⁻¹) x := (mem_center_iff.mp hz x).symm
  have he : (b x * x⁻¹) ^ p ^ a = 1 := by
    have h := c.mul_pow (p ^ a)
    rw [inv_mul_cancel_right, ← map_pow, pow, map_one, mul_one] at h
    exact h.symm
  exact mul_inv_eq_one.mp (mp H q sur cent _ hd eq a he)

end SatisfiesMp
end CatLib
