/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:38:54 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.ThreePairs
public import CatLib.NumberTheory.SmallHouse.Reflection
public import CatLib.NumberTheory.SmallHouse.Thirteen

/-! # Removing eleven and reaching conductor 420 -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {x : ℂ}

theorem Small.eleven (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m) (hd : ¬ 11 ∣ m)
    (hx : x ∈ R (m*11)) : x ∈ R m := by
  have prime : Nat.Prime 11 := by decide
  obtain ⟨A⟩ := sample (Nat.mul_pos hm prime.pos)
  have mass := small.mass h5 A hx
  obtain ⟨w,a,hw,ha,e,t,_⟩ := A.center hm prime hd dvd_rfl hx
  have mem (i) := ring_mono (dvd_mul_right m 11) (ha i)
  have low : ∑ i, A.mass (a i) < 7 := by push_cast at t; linarith
  have le : (supportOf a).card < 7 := by exact_mod_cast (A.count mem).trans_lt low
  by_cases k : (supportOf a).card ≤ 5
  · exact small.support_gap hm prime (.inl rfl) hd hx hw ha e A mass k
  have card : (supportOf a).card = 6 := by omega
  have paired := small.paired_eleven hm hd hx hw ha e A mass card
  have root (i : Fin 11) : (w^i.val)^11 = 1 := by rw [pow_right_comm,hw.pow_eq_one,one_pow]
  have inj : Function.Injective (fun i : Fin 11 => w^i.val) :=
    fun i j h => Fin.ext (hw.pow_inj i.isLt j.isLt h)
  have energy : A.energy a < 18 := by
    have l := A.support_lb mem
    have r := A.distance_formula hm prime hd dvd_rfl ha hw e
    rw [card] at l r
    push_cast at l r
    linarith
  obtain ⟨i,hi,same⟩ := A.three_pairs root inj paired mem card low energy
  apply small.support_gap hm prime (.inl rfl) hd hx hw (fun j => sub_mem (ha j) (ha i))
    (e.trans (shift prime hw _ _)) A mass
  rw [complement _ (mem_filter.mp hi).2 same,card_compl,Fintype.card_fin,card]

/-- The remaining search takes place in the real subfield of the 420th cyclotomic field. -/
theorem reduce_420 {d : ℝ} (h : IsCyclotomicInteger (d:ℂ))
    (maximal : ∀ σ : Aut, ‖σ (d:ℂ)‖ ≤ d) (lo : 2 < d) (hi : d ≤ 76/33) :
    Exceptional d ∨ (d : ℂ) ∈ R 420 := by
  rcases reduce_thirteen h maximal lo hi with l|l
  · exact .inl l
  have s : Small (d:ℂ) := ⟨Complex.conj_ofReal _,by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact lo,fun σ => (maximal σ).trans hi⟩
  by_cases h5 : (d:ℂ)^2 = 5
  · have v : d^2 = 5 := by exact_mod_cast h5
    exact .inl (.inl (.inr (.inl (by rw [← v,Real.sqrt_sq (by linarith)]))))
  exact .inr (s.eleven h5 (by decide : 0 < 420) (by decide) l)

end CatLib.CyclotomicMean
