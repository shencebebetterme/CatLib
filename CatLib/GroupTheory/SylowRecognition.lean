/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:08:50 +08:00
-/
module

public import CatLib.GroupTheory.SmallClassEquation
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Small faithful permutation representations on Sylow subgroups

A Sylow action has trivial kernel when distinct Sylow subgroups meet
trivially and the ordinary conjugacy classes exceed the possible size
of a nontrivial kernel of order prime to the chosen prime.
-/

@[expose] public section
namespace CatLib.SylowRecognition
open Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 650000

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem class_lt_normal (H : Subgroup G) [h : H.Normal] {x : G} (ne : x ≠ 1) (hx : x ∈ H) :
    (conjugatesOf x).ncard < Nat.card H := by
  have le : conjugatesOf x ⊆ (H : Set G) := by
    intro y hy
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    exact h.conj_mem x hx g
  change (conjugatesOf x).ncard < (H : Set G).ncard
  exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset le).mpr
    ⟨1,H.one_mem,fun h => ne (isConj_one_left.mp h)⟩)

/-- A short action with disjoint Sylow subgroups gives a faithful representation
under a lower bound for the size of each nonidentity conjugacy class. -/
theorem faithful {n m : ℕ} (card : Nat.card (Sylow p G) = n) (many : 1 < n)
    (unique : ∀ P Q : Sylow p G, ∀ x : G, x ≠ 1 → x ∈ P → x ∈ Q → P = Q)
    (large : ∀ x : G, x ≠ 1 → m ≤ (conjugatesOf x).ncard)
    (arith : ∀ d : ℕ, d ∣ Nat.card G / n → m < d → p ∣ d) :
    ∃ f : G →* Equiv.Perm (Fin n), Function.Injective f := by
  let f := MulAction.toPermHom G (Sylow p G)
  let e := (Finite.equivFinOfCardEq card).permCongrHom
  refine ⟨e.toMonoidHom.comp f, e.injective.comp ((MonoidHom.ker_eq_bot_iff f).mp ?_)⟩
  let K := f.ker
  have le (P : Sylow p G) : K ≤ normalizer (P : Set G) := fun g hg =>
    Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun u : Equiv.Perm (Sylow p G) => u P)
      (MonoidHom.mem_ker.mp hg))
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have dv : Nat.card K ∣ Nat.card G / n := by
    have eq := (normalizer (P : Set G)).index_mul_card
    rw [← P.card_eq_index_normalizer,card] at eq
    rw [← eq, Nat.mul_div_cancel_left _ (by omega : 0 < n)]
    exact card_dvd_of_le (le P)
  apply eq_bot_iff.mpr
  intro x hx
  change x = 1
  by_contra nx
  have prime := arith _ dv ((large x nx).trans_lt (class_lt_normal K nx hx))
  obtain ⟨y,ord⟩ := exists_prime_orderOf_dvd_card' (G := K) p prime
  have ord' : orderOf (y : G) = p := (Subgroup.orderOf_coe y).trans ord
  have ny : (y : G) ≠ 1 := fun h => (Fact.out : p.Prime).ne_one
    (ord'.symm.trans (orderOf_eq_one_iff.mpr h))
  have k : zpowers (y : G) ≤ K := zpowers_le.mpr y.property
  have small : IsPGroup p (zpowers (y : G)) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one,Nat.card_zpowers,ord'])
  have fixed (Q : Sylow p G) : (y : G) ∈ Q := by
    have r : zpowers (y : G) ≤ Q := small.sylow_mem_fixedPoints_iff.mp
      fun g => Sylow.smul_eq_iff_mem_normalizer.mpr (le Q (k g.property))
    exact r (mem_zpowers _)
  have ss : Subsingleton (Sylow p G) := ⟨fun A B => unique A B y ny (fixed A) (fixed B)⟩
  have one : Nat.card (Sylow p G) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨ss,⟨P⟩⟩
  omega

end CatLib.SylowRecognition
