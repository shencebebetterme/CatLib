/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:03:57 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeARigidity

/-! # The full type A Verlinde field in Proposition 4.7 -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Fin (n+1)
local notation "V" => exterior hn hk 1
variable (σ : ℂ ≃+* ℂ) (fix : ∀ x ∈ eigenvalueField (A n hn) k, σ x = x)

include fix in
theorem fix_initial (hn' : 2 ≤ n) (hk' : 3 ≤ k) (a : Weight (T) k)
    (bound : ∀ j, prefixSum a.val j ≤ n+1) :
    σ (letter hn k a.val 0) = letter hn k a.val 0 := by
  have fv := fix_v hn σ fix hn' hk'
  obtain ⟨p,hp⟩ := permute_letters hn (by omega : 1 ≤ k) σ fix a
  rw [hp]
  congr 1
  by_contra ne
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero ne
  obtain ⟨r,hr⟩ := p.surjective j.castSucc
  have e : κ = k+(n+1) := by rw [shiftedLevel,dualCoxeter_A]
  have le : a.val j ≤ 1 := by
    have H := bound (Fin.last n)
    have s : prefixSum a.val (Fin.last n) = (∑ i : Fin n, a.val i)+n := by
      simp [prefixSum,Fin.lt_def,Finset.sum_add_distrib]
    rw [s] at H
    exact (single_le_sum (f := fun i : Fin n => a.val i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (by omega)
  have g : letter hn k a.val r = v hn k ^ (a.val j+1) * letter hn k a.val 0 := by
    apply σ.injective
    rw [hp,hr,map_mul,map_pow,fv,hp,← hj,letter_step]
  have d := (letter_distance hn a r 0 _ (by have := bound r; omega : prefixSum a.val r +
    (a.val j+1) < κ)).mp g
  simp [prefixSum] at d

include fix in
theorem fix_u (hn' : 2 ≤ n) (hk' : 3 ≤ k) : σ (u hn k) = u hn k := by
  let h : 1 ≤ k := by omega
  let a := exterior hn h 1
  have f := fix_initial hn σ fix hn' hk' a (fun j => by rw [vector_prefix]; split <;> omega)
  have g : σ (letter hn k 0 0) = letter hn k 0 0 := fix_initial hn σ fix hn' hk'
    (Weight.vacuum (T) k) (fun j => by change Fin (n+1) at j; change prefixSum 0 j ≤ _; rw [vacuum_prefix]; omega)
  have s := letter_shift hn k 0 a.val 0 (by
    ext i
    simp [a,exterior,exteriorLabel,eps,Fin.ext_iff,eq_comm]) 0
  rw [ite_eq_left rfl] at s
  rw [s,map_mul,map_mul,g,fix_v hn σ fix hn' hk'] at f
  exact mul_right_cancel₀ (letter_ne_zero hn k 0 0)
    (mul_right_cancel₀ (show v hn k ≠ 0 from Complex.exp_ne_zero _) f)

/-- Proposition 4.7 for all n > 1 and k > 2. -/
theorem verlinde (hn' : 2 ≤ n) (hk' : 3 ≤ k) :
    eigenvalueField (T) k = cyclotomic ((n+1)*κ) := by
  apply cyclotomic_eq_of_fixed (Nat.mul_pos (by omega) ((T).shiftedLevel_pos k))
    _ (eigenvalueField_le hn)
  intro τ h
  have f := fix_u hn τ h hn' hk'
  rwa [u_eq,map_inv₀,inv_inj] at f

end CatLib.WZW.TypeA
