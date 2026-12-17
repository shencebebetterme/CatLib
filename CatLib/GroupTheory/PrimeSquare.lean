/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:35:29 +08:00
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Groups of order p²

In the noncyclic case every element has order dividing p, so the additive
group is a two-dimensional vector space over the prime field.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CatLib
open Module
open scoped Classical

private theorem elementary_rank_two (A : Type*) [AddCommGroup A] [Finite A]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] (card : Nat.card A = p^2) :
    Nonempty ((ZMod p × ZMod p) ≃+ A) := by
  have hp := (Fact.out : p.Prime)
  have rank : finrank (ZMod p) A = 2 := by
    apply Nat.pow_right_injective hp.one_lt
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := A)
    simpa only [Nat.card_zmod,card] using h.symm
  let b := (Module.finBasis (ZMod p) A).reindex (finCongr rank)
  let pair : (Fin 2 → ZMod p) ≃+ (ZMod p × ZMod p) :=
    { finTwoArrowEquiv _ with map_add' := fun _ _ => rfl }
  exact ⟨(b.equivFun.toAddEquiv.trans pair).symm⟩

/-- A group of prime-square order is either cyclic or the product of two
cyclic groups of order p. The group may live in any universe. -/
theorem group_prime_square_cases {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (card : Nat.card G = p^2) :
    Nonempty (Multiplicative (ZMod (p^2)) ≃* G) ∨
      Nonempty ((Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃* G) := by
  let : Fact p.Prime := ⟨hp⟩
  let := Nat.finite_of_card_ne_zero (α := G) (card ▸ pow_ne_zero 2 hp.ne_zero)
  by_cases cyclic : IsCyclic G
  · left
    let := cyclic
    have h : Nat.card (Multiplicative (ZMod (p^2))) = Nat.card G := by simp [card]
    exact ⟨mulEquivOfCyclicCardEq h⟩
  right
  let := IsPGroup.commGroupOfCardEqPrimeSq (G := G) card
  have exp (x : G) : x^p = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    have ord := orderOf_dvd_natCard x
    rw [card] at ord
    obtain ⟨n,hn,en⟩ := (Nat.dvd_prime_pow hp).mp ord
    have ne : n ≠ 2 := fun e => cyclic (isCyclic_of_orderOf_eq_card x (en.trans (e ▸ card.symm)))
    interval_cases n <;> simp_all
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule fun x =>
    show Additive.ofMul (x.toMul ^ p) = Additive.ofMul 1 from congrArg Additive.ofMul (exp _)
  obtain ⟨e⟩ := elementary_rank_two (Additive G) card
  exact ⟨e.toMultiplicative⟩

end CatLib

