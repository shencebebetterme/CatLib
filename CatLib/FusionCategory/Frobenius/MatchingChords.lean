/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:54:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveEndpoints

/-! # Disjoint support of nontrivial interval images forces commutativity

Any crossing pair and one additional endpoint give the five-endpoint
relation. If the nontrivial images form a matching, five of its seven
letters disappear. The two remaining images commute.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk.Cuts Disk.Intervals Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {n r : ℕ} {S : Finset ℕ}
local notation "P" => orderedMoving (n := n) r 1 S

namespace Chord
variable {α G : Type} [LinearOrder α] [Group G] {T : α → α → G}

def Matching (T : α → α → G) : Prop :=
  ∀ i j k l, i < j → k < l → T i j ≠ 1 → T k l ≠ 1 →
    i = k ∧ j = l ∨ (i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l)

theorem sparse_crossing
    (f : ∀ {i j k l m}, i < j → j < k → k < l → l < m →
      Commute ((T i k)⁻¹ * T i l * (T j l)⁻¹ * T j k)
        (T j l * (T j m)⁻¹ * T k m * (T k l)⁻¹))
    {i j k l m : α} (a : i < j) (b : j < k) (c : k < l)
    (mi : m ≠ i) (mj : m ≠ j) (mk : m ≠ k) (ml : m ≠ l)
    (van : ∀ p q : α, p < q ∧ (p ≠ i ∨ q ≠ k) ∧ (p ≠ j ∨ q ≠ l) ∧
      (p = i ∨ p = j ∨ p = k ∨ p = l ∨ p = m) ∧
      (q = i ∨ q = j ∨ q = k ∨ q = l ∨ q = m) → T p q = 1) :
    Commute (T i k) (T j l) := by
  rcases (show m < i ∨ (i < m ∧ m < j) ∨ (j < m ∧ m < k) ∨ (k < m ∧ m < l) ∨ l < m
    by grind) with h|h|h|h|h
  · have t := f h a b c
    rw [van m j (by grind),van m k (by grind),van i j (by grind),van i l (by grind),van j k (by grind)] at t
    simp only [inv_one,one_mul,mul_one] at t
    have u := Commute.inv_left_iff.mp t
    exact mul_left_cancel (a := T i k) (by simpa only [mul_assoc] using u.eq)
  · have t := f h.1 h.2 b c
    rw [van i j (by grind),van m k (by grind),van m j (by grind),van m l (by grind),van j k (by grind)] at t
    simp only [inv_one,one_mul,mul_one] at t
    exact t
  · have t := f a h.1 h.2 c
    rw [van i m (by grind),van j k (by grind),van j m (by grind),van m l (by grind),van m k (by grind)] at t
    simp only [inv_one,one_mul,mul_one] at t
    exact Commute.inv_right_iff.mp t
  · have t := f a b h.1 h.2
    rw [van i m (by grind),van j m (by grind),van j k (by grind),van k l (by grind),van k m (by grind)] at t
    simp only [inv_one,one_mul,mul_one] at t
    exact Commute.inv_inv_iff.mp t
  · have t := f a b c h
    rw [van i l (by grind),van j k (by grind),van j m (by grind),van k m (by grind),van k l (by grind)] at t
    simp only [inv_one,mul_one] at t
    have u : Commute (T i k)⁻¹ (T j l) := by
      apply (show ∀ {x y : G}, Commute (x*y⁻¹) y → Commute x y from fun {x y} v => by
        have w := v.eq
        rw [inv_mul_cancel_right,← mul_assoc] at w
        exact (eq_mul_inv_iff_mul_eq.mp w))
      exact t
    exact Commute.inv_left_iff.mp u

theorem commute (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (f : P →* G)
    (h : Matching (fun i j : S => f (edge n r i j)))
    (i j k l : S) (ij : i < j) (kl : k < l) :
    Commute (f (edge n r i j)) (f (edge n r k l)) := by
  have aux {a b c d : S} (ab : a < b) (cd : c < d) (ac : a ≤ c)
      (x : f (edge n r a b) ≠ 1) (y : f (edge n r c d) ≠ 1) :
      Commute (f (edge n r a b)) (f (edge n r c d)) := by
    by_cases ord : b ≤ c ∨ (a ≤ c ∧ d ≤ b)
    · exact (separate ok ab cd ord).map f
    have ne := h a b c d ab cd x y
    have ac' : a < c := by grind
    have cb : c < b := by grind
    have bd : b < d := by grind
    have small : ({a,b,c,d} : Finset ↥S).card < (Finset.univ : Finset ↥S).card := by
      rw [Finset.card_univ,Fintype.card_coe]
      exact lt_of_le_of_lt (by exact Finset.card_le_four) size
    obtain ⟨m,_,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
    refine sparse_crossing (T := fun i j : S => f (edge n r i j)) ?_ ac' cb bd hm.1 hm.2.2.1 hm.2.1 hm.2.2.2 ?_
    · intro u v w z q uv vw wz zq
      simpa only [map_mul,map_inv] using (five ok uv vw wz zq).map f
    intro p q hit
    by_contra z
    have u := h p q a b hit.1 ab z x
    have v := h p q c d hit.1 cd z y
    grind
  by_cases x : f (edge n r i j) = 1
  · rw [x]; exact Commute.one_left _
  by_cases y : f (edge n r k l) = 1
  · rw [y]; exact Commute.one_right _
  rcases le_total i k with o|o
  · exact aux ij kl o x y
  exact (aux kl ij o y x).symm

end Chord

end CatLib.Frobenius.External
