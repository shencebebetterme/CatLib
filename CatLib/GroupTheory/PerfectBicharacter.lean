/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:14:26 +08:00
-/
module

public import CatLib.GroupTheory.TwistedBicharacter
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs

/-! # Finite pairings and intersections of normal subgroups -/

@[expose] public section
namespace CatLib.FinitePairing
open scoped Classical
variable {A B G k : Type*} [Group A] [Group B] [Field k] [Group G]

private theorem row_sum [Fintype A] (f : A → kˣ) (mul : ∀ a b, f (a*b) = f a * f b) :
    ∑ x, (f x : k) = if ∀ x, f x = 1 then (Fintype.card A : k) else 0 := by
  split
  · rename_i e
    simp [e]
  · rename_i e
    by_contra ne
    apply e
    intro a
    have eq : (f a : k) * ∑ x, (f x : k) = ∑ x, (f x : k) := by
      rw [Finset.mul_sum]
      simpa only [Equiv.coe_mulLeft,mul,Units.val_mul] using
        Equiv.sum_comp (Equiv.mulLeft a) (fun x => (f x : k))
    exact Units.ext ((mul_eq_right₀ ne).mp eq)

/-- A left separating pairing bounds orders. Equality is precisely
separation on the other side, even for nonabelian source groups. -/
theorem order [Finite A] [Finite B] [CharZero k] (f : A → B → kˣ)
    (col : ∀ x a b, f (a*b) x = f a x * f b x)
    (row : ∀ a x y, f a (x*y) = f a x * f a y)
    (sep : ∀ a, (∀ x, f a x = 1) → a = 1) :
    Nat.card A ≤ Nat.card B ∧ (Nat.card A = Nat.card B ↔
      ∀ x, (∀ a, f a x = 1) → x = 1) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let R := Finset.univ.filter fun x => ∀ a, f a x = 1
  have one : (1 : B) ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a => by
    simpa using (row a 1 1).symm⟩
  have d : Fintype.card B = R.card * Fintype.card A := by
    suffices (Fintype.card B : k) = (R.card : k) * Fintype.card A by exact_mod_cast this
    calc
      _ = ∑ a, ∑ x, (f a x : k) := by
        rw [Finset.sum_eq_single (1 : A)]
        · have e (x : B) : f 1 x = 1 := by simpa using (col x 1 1).symm
          simp [e]
        · exact fun a _ ne => (row_sum (f a) (row a)).trans (ite_eq_right fun e => ne (sep a e))
        · simp
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [row_sum (fun a => f a _) (col _)]
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,d]
  refine ⟨Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨1,one⟩),?_⟩
  have e : Fintype.card A = R.card * Fintype.card A ↔ R.card = 1 := by
    exact ⟨fun t => Nat.eq_of_mul_eq_mul_right Fintype.card_pos
      (t.symm.trans (one_mul _).symm),fun t => by rw [t,one_mul]⟩
  rw [e,Finset.card_eq_one]
  constructor
  · rintro ⟨b,hb⟩ x hx
    have hx' : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    rw [hb,Finset.mem_singleton] at one hx'
    exact hx'.trans one.symm
  · intro p
    refine ⟨1,Finset.ext fun x => ?_⟩
    rw [Finset.mem_singleton]
    exact ⟨fun hx => p x (Finset.mem_filter.mp hx).2,fun hx => hx.symm ▸ one⟩

theorem product_order (L H : Subgroup G) [L.Normal] :
    Nat.card (L ⊔ H : Subgroup G) * Nat.card (L ⊓ H : Subgroup G) =
      Nat.card L * Nat.card H := by
  have e := L.relIndex_mul_card (L ⊔ H)
  rw [inf_of_le_left le_sup_left,Subgroup.relIndex_sup_left] at e
  rw [← e,mul_comm _ (Nat.card L),mul_assoc,Subgroup.relIndex_mul_card]

theorem cover [Finite G] (L M H : Subgroup G) [L.Normal] [M.Normal]
    (full : M ⊔ H = ⊤) (le : Nat.card (L ⊓ H : Subgroup G) ≤ Nat.card (M ⊓ H : Subgroup G)) :
    Nat.card L = Nat.card M ↔ L ⊔ H = ⊤ ∧
      Nat.card (L ⊓ H : Subgroup G) = Nat.card (M ⊓ H : Subgroup G) := by
  have l := product_order L H
  have m := product_order M H
  rw [(M ⊔ H : Subgroup G).card_eq_iff_eq_top.mpr full] at m
  constructor
  · intro eq
    rw [eq,← m] at l
    have v : L ⊔ H = ⊤ := by
      apply Subgroup.eq_top_of_le_card
      apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := ↥(L ⊓ H : Subgroup G)))
      exact (Nat.mul_le_mul_left _ le).trans l.ge
    rw [(L ⊔ H : Subgroup G).card_eq_iff_eq_top.mpr v] at l
    exact ⟨v,Nat.eq_of_mul_eq_mul_left Nat.card_pos l⟩
  · rintro ⟨v,e⟩
    rw [(L ⊔ H : Subgroup G).card_eq_iff_eq_top.mpr v,e,m] at l
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos l.symm

end CatLib.FinitePairing
