/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:05:28 +08:00
-/
module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.ClassEquation
import Mathlib.Tactic.FinCases

/-! # Four nonidentity classes in a centerless group

If four divides the order, a centralizer of a nonidentity element has
order at least three. Combined with the class equation this isolates the
classes relevant to the Sylow actions at orders twenty-four and sixty.
-/

@[expose] public section
namespace CatLib.SmallClassEquation
open Subgroup
open scoped Classical
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] [Finite G]

/-- Order two cannot occur as a centralizer order when four divides the group order.
Such a subgroup would be contained in an abelian subgroup of order four. -/
theorem centralizer_lower (four : 4 ∣ Nat.card G) {x : G} (ne : x ≠ 1) :
    3 ≤ Nat.card (centralizer {x}) := by
  let H := centralizer ({x} : Set G)
  have hx : x ∈ H := mem_centralizer_singleton_iff.mpr rfl
  have nz : 1 < Nat.card H := (one_lt_card_iff_ne_bot H).mpr fun e => ne (by
    rw [e] at hx
    exact hx)
  change 3 ≤ Nat.card H
  by_contra! lt
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨K,c,h⟩ := Sylow.exists_subgroup_card_pow_prime_le 2 (m := 2)
    (n := 1) four H (by omega) (by decide)
  have comm := IsPGroup.isMulCommutative_of_card_eq_prime_sq c
  have le : K ≤ H := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (isMulCommutative_iff.mp comm (⟨y,hy⟩ : K) ⟨x,h hx⟩))
  have b := card_le_of_le le
  omega

/-- A nonidentity class has the expected divisibility and a small upper bound. -/
theorem bounds (four : 4 ∣ Nat.card G) (z : Subsingleton (center G))
    (i : ConjClasses G) (ne : i ≠ 1) :
    2 ≤ i.carrier.ncard ∧ i.carrier.ncard ∣ Nat.card G ∧
      i.carrier.ncard * 3 ≤ Nat.card G := by
  obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective i
  have nx : x ≠ 1 := fun h => ne (h ▸ rfl)
  change 2 ≤ (conjugatesOf x).ncard ∧ (conjugatesOf x).ncard ∣ Nat.card G ∧
    (conjugatesOf x).ncard * 3 ≤ Nat.card G
  rw [← index_centralizer_eq_ncard]
  refine ⟨?_, index_dvd_card _, (Nat.mul_le_mul_left _ (centralizer_lower four nx)).trans
    (index_mul_card _).le⟩
  have notone : (centralizer {x}).index ≠ 1 := by
    intro h
    have cen : x ∈ center G := mem_center_iff.mpr fun y =>
      mem_centralizer_singleton_iff.mp ((index_eq_one.mp h).symm ▸ mem_top y)
    exact nx (congrArg Subtype.val (z.elim (⟨x,cen⟩ : center G) 1))
  have pos : (centralizer {x}).index ≠ 0 := index_ne_zero_of_finite
  omega

private theorem class_partition (five : Nat.card (ConjClasses G) = 5) :
    ∀ i : ConjClasses G, i ≠ 1 → ∃ e : Fin 5 ≃ ConjClasses G, e 0 = 1 ∧ e 1 = i ∧
      (e 1).carrier.ncard + (e 2).carrier.ncard + (e 3).carrier.ncard +
        (e 4).carrier.ncard + 1 = Nat.card G := by
  intro i ni
  let := Fintype.ofFinite (ConjClasses G)
  let f : Fin 5 ≃ ConjClasses G := Fintype.equivOfCardEq
    (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin, five])
  let g := (Equiv.swap 0 (f.symm 1)).trans f
  have g0 : g 0 = 1 := by simp [g]
  let e := (Equiv.swap 1 (g.symm i)).trans g
  have first : e 0 = 1 := by
    have nz : 0 ≠ g.symm i := fun a => ni (by rw [← g0,a,g.apply_symm_apply])
    exact (congrArg g (Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) nz)).trans g0
  have second : e 1 = i := by simp [e]
  have one : (1 : ConjClasses G).carrier = {1} := by
    ext x
    change IsConj 1 x ↔ x = 1
    exact isConj_one_right
  have sum := Group.sum_card_conj_classes_eq_card G
  rw [finsum_eq_sum_of_fintype, ← e.sum_comp, Fin.sum_univ_five, first, one,
    Set.ncard_singleton] at sum
  exact ⟨e,first,second,by omega⟩

private theorem at24 {x : ℕ} (hx : 2 ≤ x ∧ x ∣ 24 ∧ x * 3 ≤ 24) :
    x ≤ 6 ∨ x = 8 := by
  have test : ∀ n : Fin 9, n.val ∣ 24 → n.val ≤ 6 ∨ n.val = 8 := by decide
  exact test ⟨x,by omega⟩ hx.2.1

private theorem at60 {x : ℕ} (hx : 2 ≤ x ∧ x ∣ 60 ∧ x * 3 ≤ 60) :
    x ≤ 8 ∨ x = 10 ∨ x = 12 ∨ x = 15 ∨ x = 20 := by
  have test : ∀ n : Fin 21, n.val ∣ 60 →
      n.val ≤ 8 ∨ n.val = 10 ∨ n.val = 12 ∨ n.val = 15 ∨ n.val = 20 := by decide
  exact test ⟨x,by omega⟩ hx.2.1

/-- There is no conjugacy class of size two in the order twenty-four case. -/
theorem class24 (ord : Nat.card G = 24) (z : Subsingleton (center G))
    (five : Nat.card (ConjClasses G) = 5) {x : G} (ne : x ≠ 1) :
    3 ≤ (conjugatesOf x).ncard := by
  have n : ConjClasses.mk x ≠ 1 :=
    fun h => ne (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  obtain ⟨e,h0,h1,sum⟩ := class_partition five _ n
  have a (i : Fin 5) (hi : i ≠ 0) :
      2 ≤ (e i).carrier.ncard ∧ (e i).carrier.ncard ∣ 24 ∧ (e i).carrier.ncard * 3 ≤ 24 := by
    rw [← ord]
    exact bounds (by rw [ord]; decide) z _ (h0 ▸ e.injective.ne hi)
  rw [ord] at sum
  change 3 ≤ (ConjClasses.mk x).carrier.ncard
  rw [← h1]
  have b := (a 1 (by decide)).1
  have c := at24 (a 2 (by decide))
  have d := at24 (a 3 (by decide))
  have f := at24 (a 4 (by decide))
  have no5 (i : Fin 5) (hi : i ≠ 0) : (e i).carrier.ncard ≠ 5 :=
    fun h => (by decide : ¬ 5 ∣ 24) (h ▸ (a i hi).2.1)
  have j := no5 2 (by decide)
  have k := no5 3 (by decide)
  have l := no5 4 (by decide)
  omega

/-- At order sixty each nonidentity class has at least four elements.
The only class size dividing fifteen is fifteen, and it occurs at most once. -/
theorem class60 (ord : Nat.card G = 60) (z : Subsingleton (center G))
    (five : Nat.card (ConjClasses G) = 5) {x : G} (ne : x ≠ 1) :
    4 ≤ (conjugatesOf x).ncard ∧ ((conjugatesOf x).ncard ∣ 15 →
      (conjugatesOf x).ncard = 15 ∧
        ∀ y : G, (conjugatesOf y).ncard = 15 → IsConj x y) := by
  have n : ConjClasses.mk x ≠ 1 :=
    fun h => ne (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  obtain ⟨e,h0,h1,sum⟩ := class_partition five _ n
  have a (i : Fin 5) (hi : i ≠ 0) :
      2 ≤ (e i).carrier.ncard ∧ (e i).carrier.ncard ∣ 60 ∧ (e i).carrier.ncard * 3 ≤ 60 := by
    rw [← ord]
    exact bounds (by rw [ord]; decide) z _ (h0 ▸ e.injective.ne hi)
  rw [ord] at sum
  have b := (a 1 (by decide)).1
  have c := at60 (a 2 (by decide))
  have d := at60 (a 3 (by decide))
  have f := at60 (a 4 (by decide))
  have min : (e 1).carrier.ncard = 4 ∨ 6 ≤ (e 1).carrier.ncard := by omega
  change 4 ≤ (ConjClasses.mk x).carrier.ncard ∧ ((ConjClasses.mk x).carrier.ncard ∣ 15 → _)
  rw [← h1]
  refine ⟨by omega,fun dv => ?_⟩
  have full : (e 1).carrier.ncard = 15 := by
    have test : ∀ n : Fin 16, n.val ∣ 15 → n.val = 4 ∨ 6 ≤ n.val → n.val = 15 := by decide
    exact test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 15) dv)⟩ dv min
  refine ⟨?_,fun y hy => ?_⟩
  · rw [h1] at full
    exact full
  change (ConjClasses.mk y).carrier.ncard = 15 at hy
  obtain ⟨j,hj⟩ := e.surjective (ConjClasses.mk y)
  rw [← hj] at hy
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  rw [← h1, ← hj]
  fin_cases j
  · have one : (1 : ConjClasses G).carrier = {1} := by
      ext w
      exact isConj_one_right
    simp [h0,one] at hy
  · rfl
  · change (e 2).carrier.ncard = 15 at hy
    exfalso
    omega
  · change (e 3).carrier.ncard = 15 at hy
    exfalso
    omega
  · change (e 4).carrier.ncard = 15 at hy
    exfalso
    omega

end CatLib.SmallClassEquation
