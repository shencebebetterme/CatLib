/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:46:43 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Detection
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # The greedy sequences of odd orthogonal ranks and their prime subsequences -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n t b l : ℕ}

namespace Progression
open Filter

theorem increasing (l : ℕ) : StrictMono (rank l) := by
  intro i j e
  unfold rank
  have h := Nat.mul_lt_mul_of_pos_left e (by omega : 0 < 8*l+2)
  omega

theorem congruent_iff (l p : ℕ) :
    p ≡ 2*l+1 [MOD 8*l+2] ↔ ∃ t, rank l t = p := by
  constructor
  · intro e
    have h : 2*l+1 ≤ p := by
      have u := Nat.mod_le p (8*l+2)
      rw [show p%(8*l+2) = (2*l+1)%(8*l+2) from e,Nat.mod_eq_of_lt (by omega)] at u
      exact u
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' h).mp e.symm
    exact ⟨t,by unfold rank; omega⟩
  rintro ⟨t,rfl⟩
  unfold rank
  rw [add_assoc,Nat.ModEq.comm,Nat.modEq_modulus_mul_add_iff]

theorem prime_above (l m : ℕ) : ∃ t, m ≤ rank l t ∧ (rank l t).Prime := by
  have cop : Nat.Coprime (2*l+1) (8*l+2) := by
    have e := (cop_step l 0)
    simp only [rank,mul_zero,zero_add] at e
    rw [show 8*l+2 = 2*(4*l+1) by omega]
    exact (show (2*l+1).Coprime 2 from Nat.coprime_two_right.mpr ⟨l,rfl⟩).mul_right e
  obtain ⟨p,h,pr,c⟩ := frequently_atTop.mp (Nat.frequently_atTop_prime_and_modEq (by omega) cop) m
  obtain ⟨t,rfl⟩ := (congruent_iff l p).mp c
  exact ⟨t,h,pr⟩

def Fresh (l : ℕ) (s : Finset ℕ) (t : ℕ) : Prop :=
  ∀ j ∈ s, (rank l t).Coprime (rank l j)

theorem fresh_exists (l : ℕ) (s : Finset ℕ) : ∃ t, Fresh l s t := by
  obtain ⟨t,h,pr⟩ := prime_above l (s.sup (rank l)+1)
  refine ⟨t,fun j hj => pr.coprime_iff_not_dvd.mpr ?_⟩
  intro e
  have := Nat.le_of_dvd (by unfold rank; omega : 0 < rank l j) e
  have := le_sup (f:=rank l) hj
  omega

def pick (l : ℕ) (s : Finset ℕ) := Nat.find (fresh_exists l s)

def earlier (l : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | m+1 => insert (pick l (earlier l m)) (earlier l m)

def index (l i : ℕ) := pick l (earlier l i)

theorem earlier_eq (l i : ℕ) : earlier l i = (range i).image (index l) := by
  induction i with
  | zero => simp [earlier]
  | succ i ih => rw [earlier,range_add_one,image_insert,← ih]; rfl

theorem minimal (l i : ℕ) :
    IsLeast {t | ∀ j < i, (rank l t).Coprime (rank l (index l j))} (index l i) := by
  have eq (t : ℕ) : Fresh l (earlier l i) t ↔ ∀ j < i, (rank l t).Coprime (rank l (index l j)) := by
    simp [Fresh,earlier_eq]
  exact ⟨(eq _).mp (Nat.find_spec (fresh_exists _ _)),
    fun t ht => Nat.find_min' (fresh_exists _ _) ((eq _).mpr ht)⟩

theorem start (l : ℕ) : index l 0 = 0 :=
  Nat.eq_zero_of_le_zero ((minimal l 0).2 (by simp))

theorem pairwise (l : ℕ) : Pairwise (fun i j =>
    (rank l (index l i)).Coprime (rank l (index l j))) := by
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact ((minimal l j).1 i h).symm
  exact (minimal l i).1 j h

theorem greedy (l i : ℕ) :
    IsLeast {p | p ≡ 2*l+1 [MOD 8*l+2] ∧
      ∀ j < i, p.Coprime (rank l (index l j))} (rank l (index l i)) := by
  refine ⟨⟨(congruent_iff _ _).mpr ⟨_,rfl⟩,(minimal l i).1⟩,?_⟩
  rintro p ⟨hp,u⟩
  obtain ⟨t,rfl⟩ := (congruent_iff l p).mp hp
  exact (increasing l).monotone ((minimal l i).2 u)

theorem strict (hl : l%4=2) : StrictMono (index l) := by
  intro i j h
  have le : index l i ≤ index l j := (minimal l i).2
    (fun k hk => (minimal l j).1 k (lt_trans hk h))
  refine le.lt_of_ne ?_
  intro e
  have c : (rank l (index l i)).Coprime (rank l (index l j)) := pairwise l h.ne
  rw [e,Nat.coprime_self] at c
  have := big hl (index l j)
  omega

theorem contains_prime (hl : l%4=2) (pr : (rank l t).Prime) : ∃ i, index l i = t := by
  have h : ∃ i, t ≤ index l i := ⟨t,(strict hl).id_le _⟩
  refine ⟨Nat.find h,le_antisymm ((minimal l _).2 ?_) (Nat.find_spec h)⟩
  intro j hj
  have e := (increasing l) (lt_of_not_ge (Nat.find_min h hj))
  exact pr.coprime_iff_not_dvd.mpr (fun d =>
    (Nat.not_le_of_lt e) (Nat.le_of_dvd (by unfold rank; omega) d))

theorem infinite_primes (hl : l%4=2) : Set.Infinite {i | (rank l (index l i)).Prime} := by
  apply Set.infinite_of_forall_exists_gt
  intro i
  obtain ⟨t,u,p⟩ := prime_above l (rank l (index l i)+1)
  obtain ⟨j,rfl⟩ := contains_prime hl p
  exact ⟨j,p,((increasing l).comp (strict hl)).lt_iff_lt.mp u⟩

end Progression
end CatLib.WZW.TypeB
