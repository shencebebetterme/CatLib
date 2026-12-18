/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:35:49 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Substitution
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Isolating one rank by a square of a Galois automorphism -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A recursive family avoiding any need for primes in arithmetic progressions. -/
def previous : ℕ → ℕ
  | 0 => 1
  | i+1 => previous i * (18 * previous i + 5)

def rankAt (i : ℕ) := 18 * previous i + 5

theorem rank_ge (i : ℕ) : 2 ≤ rankAt i := by unfold rankAt; omega

theorem previous_eq (i : ℕ) : previous i = ∏ j ∈ Finset.range i, rankAt j := by
  induction i with
  | zero => simp [previous]
  | succ i ih => rw [Finset.prod_range_succ,← ih];rfl

theorem prev_cop (i : ℕ) : (previous i).Coprime 5 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [previous]
    refine ih.mul_left ?_
    have e : 18 * previous i + 5 ≡ 18 * previous i [MOD 5] := by simp [Nat.ModEq]
    exact e.gcd_eq.trans ((show Nat.Coprime 18 5 by decide).mul_left ih)

theorem pairwise_cop : Pairwise (fun i j => (rankAt i).Coprime (rankAt j)) := by
  have aux (i j : ℕ) (h : i < j) : (rankAt j).Coprime (rankAt i) := by
    have d : rankAt i ∣ previous j := by
      rw [previous_eq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)
    have e : rankAt j ≡ 5 [MOD rankAt i] := by
      change 18 * previous j + 5 ≡ 5 [MOD rankAt i]
      rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d 18)]
      simp
    have e' : rankAt i ≡ 18 * previous i [MOD 5] := by simp [rankAt,Nat.ModEq]
    exact e.gcd_eq.trans (Nat.gcd_comm _ _ |>.trans (e'.gcd_eq.trans
      ((show Nat.Coprime 18 5 by decide).mul_left (prev_cop i))))
  intro i j h
  rcases lt_or_gt_of_ne h with e|e
  · exact (aux i j e).symm
  · exact aux j i e

theorem cop16 (i : ℕ) : (rankAt i).Coprime 16 := by
  have e : rankAt i ≡ 1 [MOD 2] := by unfold rankAt Nat.ModEq; omega
  exact (show (rankAt i).Coprime 2 from e.gcd_eq.trans (by simp)).pow_right 4

theorem isolate (i : ℕ) (s : Finset ℕ) :
    ∃ σ : ℂ ≃+* ℂ, onRoots (σ.trans σ) (rankAt i) (9+8*rankAt i) ∧
      ∀ j ∈ s, j ≠ i → onRoots (σ.trans σ) (rankAt j) 1 := by
  let r := rankAt i
  let b := 16 * ∏ j ∈ s.erase i, rankAt j
  have rb : r.Coprime b := (cop16 i).mul_right (Nat.Coprime.prod_right fun j hj =>
    pairwise_cop (Finset.mem_erase.mp hj).1.symm)
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder rb 3 1
  have e : r ≡ 2 [MOD 3] := by unfold r rankAt Nat.ModEq; omega
  have ca : (r*b).Coprime a := by
    apply Nat.Coprime.symm
    exact Nat.Coprime.mul_right (ha.gcd_eq.trans ((Nat.gcd_comm _ _).trans (e.gcd_eq.trans
      (by decide)))) (hb.gcd_eq.trans (by simp))
  have bp : 0 < b := Nat.mul_pos (by decide)
    (Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le (by decide : 0 < 2) (rank_ge j))
  have rp : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (rank_ge i)
  obtain ⟨σ,u⟩ := CyclotomicProjection.power_automorphism (Nat.mul_pos rp bp) ca
  have action (n k : ℕ) (d : 16*n ∣ r*b) (g : a*a ≡ k [MOD 16*n]) :
      onRoots (σ.toRingEquiv.trans σ.toRingEquiv) n k := by
    intro z hz
    have h : z^(r*b) = 1 := by
      obtain ⟨m,hm⟩ := d
      rw [hm,pow_mul,hz,one_pow]
    change σ (σ z) = _
    rw [u _ h,map_pow,u _ h,← pow_mul]
    exact pow_eq_pow_of_modEq g hz
  refine ⟨σ.toRingEquiv,action r _ ?_ ?_,?_⟩
  · rw [Nat.mul_comm 16]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  · apply (Nat.modEq_and_modEq_iff_modEq_mul (cop16 i).symm).mp
    have h16 : a ≡ 1 [MOD 16] := hb.of_dvd (dvd_mul_right _ _)
    refine ⟨(h16.mul h16).trans ?_,(ha.mul ha).trans ?_⟩
    · unfold rankAt Nat.ModEq
      omega
    · exact Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl 9)
  · intro j hj ne
    have d : 16*rankAt j ∣ b := Nat.mul_dvd_mul_left _
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne,hj⟩))
    exact action _ 1 (dvd_mul_of_dvd_right d _) ((hb.mul hb).of_dvd d)

end CatLib.WZW.TypeB
