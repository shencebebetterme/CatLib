/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:36:10 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.TypeDChain
public import CatLib.Models.WZW.Metaplectic.Links

/-! # The full cosine block in type D -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD.LevelTwo
open CategoryTheory DynkinType Corner Metaplectic Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2000000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "L" => Weight (T) 2
local notation "O" => Weight.vacuum (T) 2
local notation "V" => vector hn (k := 2) (by decide)
local notation "R" => vector hn (k := 1) le_rfl
local notation "J" => along (R) 2
local notation "G" => exterior hn (k := 2) le_rfl
local notation "m₀" => (n-1)
local notation "N" => (2*n)
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "χ" => characterBasis (T) 2
local notation "U" => fun r => along (spin hn (k := 1) le_rfl r) 2

theorem first_letter : letter hn 2 0 (i₀) * v hn 2 = -1 := by
  have e : (T).shiftedLevel 2 = N := by rw [shiftedLevel,dualCoxeter_D]; omega
  have p := shift_spin hn 0 (i₀)
  rw [Pi.single_zero] at p
  rw [letter_eq,p,zpow_natCast,← halfStep_sq,← pow_add,
    show 2*(n-1-(i₀).val)+0+2 = (T).shiftedLevel 2 by rw [e]; simp; omega]
  exact half_turn ((T).shiftedLevel_pos 2)

theorem self_entry : (χ) (V) (V) = zeta (N) + (zeta (N))⁻¹ := by
  have p (a : L) : (T).probeValue 2 (V).integrableModule a.val = (χ) (V) a := by
    rw [characterBasis_apply]
    exact ((T).probeValue_integrable 2 (V) a).trans
      ((V).actualCharacter_eq a ((T).characters (V)))
  have at_zero : (T).probeValue 2 (V).integrableModule 0 = 2 := by
    have h := p (O)
    rw [characterBasis_apply,character_qdim,vector_two] at h
    exact h.trans (by norm_num)
  have e : (V).degree = (fun i : Fin n => ((0 : Fin n → ℕ) i : ℤ)) + eps (i₀) := by
    rw [vector_degree hn _ (i₀) rfl]
    ext i
    simp [step]
  have l := letter_shift hn 2 0 (V).val (i₀) e
  have d : ∑ i, (y hn 2 (V).val i - y hn 2 0 i) = -2 + (v hn 2 + (v hn 2)⁻¹) := by
    rw [sum_eq_single (i₀)]
    · have z : letter hn 2 0 (i₀) = -(v hn 2)⁻¹ := by
        apply mul_right_cancel₀ (v_ne_zero hn 2)
        rw [first_letter,neg_mul,inv_mul_cancel₀ (v_ne_zero hn 2)]
      rw [y,y,l,ite_eq_left rfl,first_letter,z,inv_neg,inv_neg,inv_inv]
      norm_num
      ring
    · intro i _ u
      simp [y,l, u]
    simp
  rw [sum_sub_distrib] at d
  rw [← p,vector_probe]
  rw [vector_probe] at at_zero
  have h : zeta (N) = v hn 2 := by
    rw [v,show (T).shiftedLevel 2 = N by rw [shiftedLevel,dualCoxeter_D]; omega]
    rfl
  rw [h]
  linear_combination at_zero + d

theorem left_block : (chain hn).block 0 = {O,J} := rfl

theorem cosine_block (i j : ℕ) (ilo : 1 ≤ i) (ihi : i ≤ m₀)
    (jlo : 1 ≤ j) (jhi : j ≤ m₀) :
    link ((G) i) ((G) j) = 4 * (Real.cos (2 * i * j * Real.pi / (N : ℕ)) : ℂ) :=
  (chain hn).block_link (self_entry hn)
    ((chain hn).initial (vector_integral hn) (phase_self hn _) (left_block hn) (left_distinct hn))
    i j ilo ihi jlo jhi

theorem left_phase {a : Weight (T) 1} (p : Integral a) :
    value a (J) = value a (V) ^ 2 :=
  (chain hn).phases p 0 (by omega) _ (by simp [left_block])

theorem gamma_phase {a : Weight (T) 1} (p : Integral a)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m₀) : value a ((G) i) = value a (V) ^ i := by
  simpa only [ite_eq_right (show i ≠ 0 by omega)] using (chain hn).phases p i
    (by omega) ((G) i) (by simp [(chain hn).inner i lo hi])

theorem right_block : (chain hn).block (n-1+1) = {(U) true,(U) false} := by
  change blocks (G) (n-1) {O,J} {(U) true,(U) false} (n-1+1) = _
  simp [blocks]

theorem right_phase {a : Weight (T) 1} (p : Integral a) (r : Bool) :
    value a ((U) r) = value a (V) ^ n := by
  have h := (chain hn).phases p (n-1+1) le_rfl ((U) r) (by cases r <;> simp [right_block])
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),ite_eq_right (by omega)] at h

theorem spin_sign (r : Bool) : value (spin hn (k := 1) le_rfl r) (V) = -1 := by
  rw [symmetric]
  exact phase_spin hn (k := 1) le_rfl r

end CatLib.WZW.TypeD.LevelTwo
