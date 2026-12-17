/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:38:26 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Edge
public import CatLib.Modular.WZW.TypeE7Collision
public import CatLib.Modular.WZW.PhaseGroups

/-! # Normalized twist tests for E₇ minuscule products

The highest shift has phase one. All gaps are measured in units
of the primitive root of order twice the shifted level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

def ratio (a : L) (x : W) : ℂ := a.twist * (u k * letter k a.val 0) / closedTwist k x

def gap (a : L) (i : Fin 28) : ℤ := position a.val 0 - position a.val i

def Outside (a : L) (j : Fin 28) (x : W) : Prop :=
  OutsideArc (v k) (N) 0 (gap a j).toNat (ratio a x)

theorem ratio_step (a : L) (x : W) (i : Fin 28) (h : x.degree = a.degree + eps i) :
    ratio a x = letter k a.val 0 / letter k a.val i := by
  rw [ratio,twist_shift k a x i h,mul_div_mul_left _ _ a.twist_ne_zero,
    mul_div_mul_left _ _ (u_ne_zero k)]

theorem ratio_pow (a : L) (x : W) (i : Fin 28) (h : x.degree = a.degree + eps i) :
    ratio a x = v k ^ gap a i := by
  rw [ratio_step a x i h,letter_eq,letter_eq,gap,zpow_sub₀ (v_ne_zero k)]

theorem ratio_up (a : L) (x : W) (i : Fin 28) (h : x.degree = a.degree + eps i)
    (hl : 0 ≤ gap a i) : ratio a x = v k ^ (gap a i).toNat := by
  rw [ratio_pow a x i h, ← zpow_natCast, Int.toNat_of_nonneg hl]

theorem ratio_top (a : L) (x : W) (h : x.degree = a.degree + eps 0) : ratio a x = 1 := by
  rw [ratio_step a x 0 h,div_self (letter_ne_zero _ _ _)]

theorem ratio_down (a b : L) (i : Fin 28) (h : a.degree = b.degree + eps i) :
    ratio a (closedLabel b) = v k ^ (position a.val 0 + position a.val i) := by
  have he := twist_shift k b (closedLabel a) i h
  rw [closedTwist_closedLabel] at he
  have hu : u k * u k = v k ^ (3 : ℤ) := by
    rw [u,v,← Complex.exp_add,← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hp := position_shift b a i h i
  rw [eps_length] at hp
  rw [ratio,closedTwist_closedLabel,he, mul_assoc b.twist,mul_div_cancel_left₀ _ b.twist_ne_zero,
    letter_eq,letter_eq,zpow_add₀ (v_ne_zero k),hp,zpow_add₀ (v_ne_zero k),← hu]
  ring

theorem outside_up (a : L) (j : Fin 28) (x : W) (i : Fin 28)
    (h : x.degree = a.degree + eps i)
    (lo : (gap a j).toNat < gap a i) (hi : gap a i < (N : ℕ)) : Outside a j x :=
  ⟨(gap a i).toNat,by omega, Or.inr (by omega),ratio_up a x i h (by omega)⟩

theorem outside_down (a b : L) (j i : Fin 28) (h : a.degree = b.degree + eps i)
    (lo : (gap a j).toNat < position a.val 0 + position a.val i)
    (hi : position a.val 0 + position a.val i < (N : ℕ)) : Outside a j (closedLabel b) := by
  refine ⟨(position a.val 0 + position a.val i).toNat,by omega, Or.inr (by omega),?_⟩
  rw [ratio_down a b i h,← zpow_natCast,Int.toNat_of_nonneg (by omega)]

theorem row_tests (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk) :
    (1 : W → ℂ) ∈ tests (probeDifference hk a (V) f) ∧
    ratio a ∈ tests (probeDifference hk a (V) f) ∧
    (fun x => (ratio a x)⁻¹) ∈ tests (probeDifference hk a (V) f) ∧
    (fun x : W => ∑ j, y k x.val j) ∈ tests (probeDifference hk a (V) f) := by
  obtain ⟨hr,hi⟩ := twist_tests hk a (V) f (vector_character hk) (closed_balancing hk a (V) f e)
  refine ⟨probeDifference_sum hk a (V) f e (vector_character hk) (E₇.one_mem_probeSpace k),
    ?_,?_,?_⟩
  · convert (tests _).smul_mem (u k * letter k a.val 0) hi using 1
    ext x
    simp only [ratio,Pi.smul_apply,smul_eq_mul,inv_div]
    ring
  · convert (tests _).smul_mem (u k * letter k a.val 0)⁻¹ hr using 1
    ext x
    simp only [ratio,Pi.smul_apply,smul_eq_mul,inv_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have hp := probeDifference_sum hk a (V) f e (vector_character hk)
    (mem_probeSpace (V) (vector_character hk))
  simp_rw [vector_probe] at hp
  exact hp

end CatLib.WZW.TypeE7
