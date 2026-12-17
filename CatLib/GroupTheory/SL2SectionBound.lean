/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:58:32 +08:00
-/
module

public import CatLib.GroupTheory.PSL2Split
public import CatLib.GroupTheory.PSL2Nonsplit
import CatLib.GroupTheory.SolvableRadical

/-! # Detecting a Howlett–Isaacs prime with a projective SL₂ subgroup

An embedded central quotient of SL₂(E) both bounds the index of a
solvable subgroup and exhibits a large cyclic subgroup. For the
multiplier test it suffices to have an upper bound for the p-part of
the ambient group order. No simplicity assumption is used.
-/

public section
namespace CatLib.SL2Section

open Matrix Subgroup PSL2Prime
open scoped MatrixGroups

universe w
variable {E S : Type*} [Field E] [Group S]

/-- Elements of the center of SL₂ have order dividing two. -/
theorem center_square {x : SL(2,E)} (hx : x ∈ center SL(2,E)) : x^2 = 1 := by
  obtain ⟨r,hr,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hx
  rw [Fintype.card_fin] at hr
  apply Subtype.ext
  change (x^2).val = (1 : SL(2,E)).val
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, ← he, ← pow_two, ← map_pow, hr, map_one,
    Matrix.SpecialLinearGroup.coe_one]

variable [Finite E] [Finite S]

/-- The diagonal kernel is killed by two, so the order of the field
units divides twice the order of the split torus. -/
theorem split_card_dvd (E : Type*) [Field E] [Finite E] :
    Nat.card E - 1 ∣ 2 * Nat.card (splitTorus E) := by
  obtain ⟨t,ht⟩ : IsCyclic Eˣ := inferInstance
  let π := QuotientGroup.mk' (center SL(2,E))
  let g : splitTorus E :=
    ⟨π (diagonalHom E t), mem_map_of_mem π (show diagonalHom E t ∈ (diagonalHom E).range from ⟨_,rfl⟩)⟩
  have h : diagonalHom E t ^ Nat.card (splitTorus E) ∈ center SL(2,E) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (_ ^ _) = 1
    rw [map_pow]
    exact congrArg (splitTorus E).subtype (pow_card_eq_one' (x := g))
  rw [← Nat.card_units E, ← orderOf_eq_card_of_forall_mem_zpowers ht, mul_comm]
  apply orderOf_dvd_of_pow_eq_one
  apply diagonalHom_injective
  rw [pow_mul, map_pow, map_pow, center_square h, map_one]

/-- Restrict the coset action to the projective image of SL₂ and
apply its split torus bound. -/
theorem solvable_degree_split (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    (hE : 4 ≤ Nat.card E) (J : Subgroup S) (sol : Group.IsSolvable J) :
    Nat.card (splitTorus E) < J.index := by
  have : Group.IsSolvable f.ker :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective cent)
  let K := J.comap f
  have : Group.IsSolvable K := solvable_comap f J
  let π := QuotientGroup.mk' (center SL(2,E))
  have proper := proper_of_solvable hE (K.map π)
    (Group.isSolvable_of_surjective (π.subgroupMap_surjective K))
  have small := split_order_lt_index hE _ proper
  have le : (K.map π).index ≤ K.index :=
    Nat.le_of_dvd Nat.card_pos (K.index_map_dvd (QuotientGroup.mk'_surjective _))
  have le' : K.index ≤ J.index := by
    rw [show K = J.comap f from rfl, index_comap, ← J.relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)
  exact lt_of_lt_of_le small (le.trans le')

/-- A lower bound independent of the parity of the field order. -/
theorem solvable_degree (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    (hE : 4 ≤ Nat.card E) (J : Subgroup S) (sol : Group.IsSolvable J) :
    Nat.card E - 1 < 2 * J.index := by
  have := solvable_degree_split f cent hE J sol
  have := Nat.le_of_dvd (Nat.mul_pos (by decide) Nat.card_pos) (split_card_dvd E)
  omega

omit [Finite S] in
/-- Odd prime divisors of SL₂ survive the central kernel. -/
theorem prime_dvd (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (d : p ∣ Nat.card SL(2,E)) : p ∣ Nat.card S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := SL(2,E)) p d
  have nz : f x ≠ 1 := by
    intro h
    have dv := orderOf_dvd_of_pow_eq_one (center_square (cent (MonoidHom.mem_ker.mpr h)))
    rw [hx] at dv
    exact odd ((Nat.dvd_prime Nat.prime_two).mp dv |>.resolve_left hp.ne_one)
  have ord := orderOf_eq_prime (x := f x) (p := p) (by rw [← map_pow, ← hx, pow_orderOf_eq_one,
    map_one]) nz
  exact ord ▸ orderOf_dvd_natCard (f x)

/-- A prime occurring only once cannot be the base of a solvable
subgroup index when it does not exceed the order of the split torus. -/
theorem index_excluded (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    (hE : 4 ≤ Nat.card E) {p : ℕ} (hp : p.Prime)
    (sq : ¬ p^2 ∣ Nat.card S) (le : p ≤ Nat.card (splitTorus E)) : SatisfiesCp S p := by
  intro J sol n eq
  have small := le.trans_lt (solvable_degree_split f cent hE J sol)
  have two : 2 ≤ n := by
    by_contra! lt
    have lo := hp.two_le
    interval_cases n <;> simp_all
  exact sq ((pow_dvd_pow p two).trans (eq ▸ J.index_dvd_card))

/-- A cyclic subgroup accounting for the whole p-part of the ambient
order is obtained by projecting the nonsplit torus of SL₂. -/
theorem multiplier (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    {m p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (cop : ¬ p ∣ m)
    (dvd : p ∣ Nat.card E + 1) (bound : Nat.card S ∣ m * (Nat.card E + 1)) :
    p ∣ Nat.card S ∧ SatisfiesMp.{w} S p := by
  obtain ⟨g,d⟩ := nonsplit_order E
  let H := zpowers (f g)
  have reach : Nat.card E + 1 ∣ 2 * Nat.card H := by
    rw [Nat.card_zpowers, mul_comm]
    apply d.trans
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    exact center_square (cent (by rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]))
  have no : ¬ p ∣ 2 := fun h =>
    odd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have div := (hp.dvd_mul.mp (dvd.trans reach)).resolve_left no
  have idx : H.index ∣ m * 2 := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α := H))
    rw [index_mul_card, mul_assoc]
    exact bound.trans (mul_dvd_mul_left m reach)
  exact ⟨div.trans H.card_subgroup_dvd_card, multiplier_of_cyclic_index H hp
    fun a => hp.not_dvd_mul cop no (a.trans idx)⟩

/-- Simultaneous multiplier and solvable-index tests from an SL₂ section. -/
theorem criterion (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    (hE : 4 ≤ Nat.card E) {m p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (cop : ¬ p ∣ m)
    (dvd : p ∣ Nat.card E + 1) (bound : Nat.card S ∣ m * (Nat.card E + 1))
    (small : ∀ i : ℕ, p^i ∣ Nat.card E + 1 → 2 * p^i ≤ Nat.card E - 1) :
    p ∣ Nat.card S ∧ SatisfiesMp.{w} S p ∧ SatisfiesCp S p := by
  obtain ⟨div,mp⟩ := multiplier.{w} f cent hp odd cop dvd bound
  refine ⟨div,mp,?_⟩
  intro J sol i eq
  have d := J.index_dvd_card.trans bound
  rw [eq] at d
  have lt := solvable_degree f cent hE J sol
  rw [eq] at lt
  exact lt.not_ge (small i (((hp.coprime_iff_not_dvd.mpr cop).pow_left i).dvd_of_dvd_mul_left d))

end CatLib.SL2Section
