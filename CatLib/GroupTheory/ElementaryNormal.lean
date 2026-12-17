/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:54:43 +08:00
-/
module

public import CatLib.GroupTheory.SolvableRadical
public import Mathlib.GroupTheory.Nilpotent

/-! # Elementary abelian minimal normal subgroups

All minimum conditions in this file concern normality in the ambient group.
A nontrivial solvable normal subgroup of a finite group contains a minimal
normal subgroup. Its derived group is proper and hence trivial. The same
argument with the subgroup killed by a prime gives prime exponent.
-/

@[expose] public section
namespace CatLib
open Subgroup
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The part of an abelian subgroup killed by n, as a subgroup of G. -/
def killedBy (A : Subgroup G) [IsMulCommutative A] (n : ℕ) : Subgroup G where
  carrier := {x | x ∈ A ∧ x ^ n = 1}
  one_mem' := ⟨A.one_mem,one_pow _⟩
  mul_mem' {x y} hx hy := by
    have h : Commute x y :=
      congrArg Subtype.val (mul_comm (⟨x,hx.1⟩ : A) (⟨y,hy.1⟩ : A))
    exact ⟨A.mul_mem hx.1 hy.1,by rw [h.mul_pow,hx.2,hy.2,one_mul]⟩
  inv_mem' {x} hx := ⟨A.inv_mem hx.1,by rw [inv_pow,hx.2,inv_one]⟩

theorem mem_killedBy {A : Subgroup G} [IsMulCommutative A] {n : ℕ} {x : G} :
    x ∈ killedBy A n ↔ x ∈ A ∧ x ^ n = 1 := Iff.rfl

instance killedBy_normal (A : Subgroup G) [IsMulCommutative A] [hA : A.Normal] (n : ℕ) :
    (killedBy A n).Normal where
  conj_mem x hx g := by
    refine ⟨hA.conj_mem _ hx.1 _,?_⟩
    change (MulAut.conj g x) ^ n = 1
    rw [← map_pow,hx.2,map_one]

variable [Finite G]

/-- A solvable minimal normal subgroup is abelian of prime exponent. -/
theorem minimal_normal_elementary (A : Subgroup G) [A.Normal] [Group.IsSolvable A]
    (hne : A ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K) :
    ∃ p : ℕ, p.Prime ∧ IsMulCommutative A ∧ ∀ x : A, x ^ p = 1 := by
  have hnt : Nontrivial A := A.bot_or_nontrivial.resolve_left hne
  have lt : ⁅A,A⁆ < A := by
    rw [← A.range_subtype,MonoidHom.range_eq_map,← map_commutator,map_subtype_lt_map_subtype]
    exact Group.IsSolvable.commutator_lt_top_of_nontrivial A
  have ab : IsMulCommutative A := by
    apply commutator_self_eq_bot_iff.mp
    by_contra ne
    exact lt.not_ge (hmin _ inferInstance ne lt.le)
  let p := (Nat.card A).minFac
  have hp : p.Prime := Nat.minFac_prime (A.one_lt_card_iff_ne_bot.mpr hne).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p (Nat.minFac_dvd _)
  have ne : killedBy A p ≠ ⊥ := by
    intro e
    have hx' : (x : G) ∈ killedBy A p := by
      refine ⟨x.property,?_⟩
      rw [← hx,← Subgroup.coe_pow,pow_orderOf_eq_one,Subgroup.coe_one]
    rw [e,mem_bot] at hx'
    have ex : x = 1 := Subtype.ext hx'
    exact hp.ne_one (by simpa [ex] using hx.symm)
  have full := hmin (killedBy A p) inferInstance ne (fun _ h => h.1)
  exact ⟨p,hp,ab,fun y => Subtype.ext (full y.property).2⟩

/-- Choose a minimal normal subgroup of G inside a prescribed solvable
normal subgroup, retaining the full minimality condition. -/
theorem exists_minimal_normal_elementary (S : Subgroup G) [S.Normal] [Group.IsSolvable S]
    (hne : S ≠ ⊥) :
    ∃ (A : Subgroup G) (p : ℕ), A.Normal ∧ A ≠ ⊥ ∧ A ≤ S ∧
      (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K) ∧
      p.Prime ∧ IsMulCommutative A ∧ ∀ x : A, x ^ p = 1 := by
  obtain ⟨A,⟨hA,ne,le⟩,hm⟩ :=
    (Set.toFinite {A : Subgroup G | A.Normal ∧ A ≠ ⊥ ∧ A ≤ S}).exists_minimal
      ⟨S,inferInstance,hne,le_rfl⟩
  have hs : Group.IsSolvable A :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective le)
  have hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K :=
    fun K hk nk lk => hm ⟨hk,nk,lk.trans le⟩ lk
  obtain ⟨p,hp⟩ := minimal_normal_elementary A ne hmin
  exact ⟨A,p,hA,ne,le,hmin,hp⟩

end CatLib
