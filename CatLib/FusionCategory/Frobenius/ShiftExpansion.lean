/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:59:28 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrderedModes

/-! # Newton expansion of shift vectors
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {x y : ℂ} {u v : Samples} {P Q : ℂ[X]}

theorem twisted_diff (h : x ≠ 0) (f : Samples) (n j : ℕ) :
    ((shift - x • 1)^n) f j =
      ((fwdDiff (1:ℕ))^[n] (fun z => f z / x^z)) j * x^(j+n) := by
  induction n generalizing j with
  | zero => simp [div_mul_cancel₀ _ (pow_ne_zero _ h)]
  | succ n ih =>
    rw [pow_succ',End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply]
    change ((shift - x • 1)^n) f (j+1) - x * ((shift - x • 1)^n) f j = _
    rw [ih,ih,iterate_succ_apply',fwdDiff,
      show j+1+n = j+n+1 by omega,show j+(n+1) = j+n+1 by omega,pow_succ]
    ring

theorem newton {f : Samples} {d : ℕ} (hd : (fwdDiff (1 : ℕ))^[d] f = 0) :
    ∃ P : ℂ[X], ∀ j : ℕ, f j = P.eval (j:ℂ) := by
  let a (i : ℕ) := (fwdDiff (1 : ℕ))^[i] f 0
  refine ⟨∑ i ∈ Finset.range d, descPochhammer ℂ i * C (a i / i.factorial),fun j => ?_⟩
  have e := shift_eq_sum_fwdDiff_iter (1:ℕ) f j 0
  rw [smul_eq_mul,mul_one,zero_add] at e
  rw [e,eval_finsetSum]
  apply Finset.sum_congr_of_eq_on_inter
  · intro i _ hi
    have di : d ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le di
    have z : fwdDiff (1:ℕ) (0:Samples) = 0 := funext fun _ => sub_self _
    rw [Nat.add_comm d,iterate_add_apply,hd,iterate_fixed z,Pi.zero_apply,smul_zero]
  · intro i _ hi
    have le : j < i := by simp only [Finset.mem_range] at hi; omega
    have z := Nat.cast_choose_eq_descPochhammer_div ℂ j i
    rw [Nat.choose_eq_zero_of_lt le,Nat.cast_zero] at z
    rw [eval_mul,eval_C,show ∀ (u v w : ℂ), u * (v / w) = (u / w)*v by intros; ring,← z,zero_mul]
  · intro i _ _
    rw [eval_mul,eval_C,nsmul_eq_mul,Nat.cast_choose_eq_descPochhammer_div]
    dsimp only [a]
    ring

theorem wave_of_mem (h : x ≠ 0) (k : u ∈ shift.maxGenEigenspace x) :
    ∃ P : ℂ[X], u = wave x P := by
  obtain ⟨d,e⟩ := (shift.mem_maxGenEigenspace x u).mp k
  have hd : (fwdDiff (1:ℕ))^[d] (fun i => u i / x^i) = 0 := by
    ext1 j
    have z := congrFun e j
    rw [twisted_diff h,Pi.zero_apply] at z
    exact (mul_eq_zero.mp z).resolve_right (pow_ne_zero _ h)
  obtain ⟨P,t⟩ := newton hd
  exact ⟨P,funext fun j => (div_eq_iff (pow_ne_zero _ h)).mp (t j)⟩

theorem priority_one (κ : ℂ ≃+* PadicAlgCl ℓ) : priority κ 1 = 0 := by
  simp only [priority,norm_one,Real.log_one,coord_one,Complex.zero_re,Complex.zero_im]
  rfl

theorem expand (h : 0 < priority κ x) : x ≠ 1 := by
  intro e
  rw [e,priority_one] at h
  exact lt_irrefl _ h

end CatLib.Frobenius.Growth.Torus
