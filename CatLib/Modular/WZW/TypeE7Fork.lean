/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:44:34 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Critical
public import CatLib.Modular.WZW.TypeE7Collision
public import CatLib.Modular.WZW.TypeE7FourTests

/-! # The E₇ row at the sum of nodes zero and one

This row has four possible residual shifts. The determinant factors
into ordinary cyclotomic terms and a reciprocal polynomial. Cosine
monotonicity gives the sign of the latter at all positive levels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Fork

def core (q : ℂ) : ℂ :=
  q^20 + q^18 - q^14 - q^12 - q^10 - q^8 - q^6 + q^2 + 1

private theorem center (q : ℂ) (hq : q ≠ 0) :
    core q = q^10 * ((q^10 + (q^10)⁻¹) + (q^8 + (q^8)⁻¹) -
      (q^4 + (q^4)⁻¹) - (q^2 + (q^2)⁻¹) - 1) := by
  unfold core
  field_simp
  ring

theorem core_ne (k : ℕ) : core (v k) ≠ 0 := by
  have hv := v_ne_zero k
  rw [center _ hv,Critical.cos_phase,Critical.cos_phase,Critical.cos_phase,Critical.cos_phase]
  apply mul_ne_zero (pow_ne_zero _ hv)
  have h₁ : 0 < Critical.angle k := by
    unfold Critical.angle
    have := E₇.shiftedLevel_pos k
    positivity
  have h₂ : Critical.angle k ≤ Real.pi / 18 := by
    unfold Critical.angle
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    rw [shiftedLevel,show E₇.dualCoxeter = 18 from by decide]
    exact_mod_cast (show 18 ≤ k+18 by omega)
  have h₃ := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := 4 * Critical.angle k) (y := 10 * Critical.angle k)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  have h₄ := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := 2 * Critical.angle k) (y := 8 * Critical.angle k)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  norm_num only [Nat.cast_ofNat]
  rw [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
  exact ne_of_lt (by linarith)

def row : Fin 4 → Fin 28 := ![0,6,12,13]
def ratio (q : ℂ) : Fin 4 → ℂ := ![1,q^12,q^14,q^18]
def inverse (q : ℂ) : Fin 4 → ℂ := ![q^18,q^6,q^4,1]

def exponent : Fin 4 → Fin 28 → ℕ :=
  ![![70,66,64,62,60,58,56,54,52,50,48,44,54,50,48,46,46,44,44,40,42,42,38,40,38,36,38,36],
    ![68,66,64,62,60,56,58,54,52,50,48,46,52,50,48,46,44,44,42,42,40,40,38,38,38,36,36,36],
    ![68,66,64,62,60,58,54,52,50,48,46,44,56,50,48,46,46,44,44,42,42,42,40,40,36,38,38,34],
    ![68,66,64,62,58,56,56,54,50,48,46,44,54,52,48,46,46,44,44,42,42,40,40,38,38,36,36,36]]

theorem exponent_eq : ∀ (i : Fin 4) (j : Fin 28),
    (exponent i j : ℤ) = 35 + position ![1,1,0,0,0,0,0] j + twicePair (eps (row i)) j ∧
    exponent i j ≤ 70 := by decide +kernel

def value (q : ℂ) (i : Fin 4) : ℂ :=
  ∑ j : Fin 28, (q^(exponent i j) + q^(70 - exponent i j))

theorem factor (q : ℂ) : (momentMatrix (ratio q) (inverse q) (value q)).det =
    -(q^12) * (q^18-1) * (q^14-1) * (q^12-1) * (q^8-1) * (q^6-1) * (q^2-1)^2 * core q := by
  rw [moment_det]
  norm_num [ratio,inverse,value,core,exponent,Fin.sum_univ_succ]
  ring

theorem determinant (k : ℕ) :
    (momentMatrix (ratio (v k)) (inverse (v k)) (value (v k))).det ≠ 0 := by
  rw [factor]
  have h (m : ℕ) (hl : 0 < m) (hu : m ≤ 18) : v k ^ m - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    apply (v_primitive k).pow_ne_one_of_pos_of_lt hl.ne'
    rw [shiftedLevel,show E₇.dualCoxeter = 18 from by decide]
    omega
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (v_ne_zero k))) (h 18 (by decide) le_rfl))
    (h 14 (by decide) (by decide))) (h 12 (by decide) (by decide))) (h 8 (by decide) (by decide)))
    (h 6 (by decide) (by decide))) (pow_ne_zero _ (h 2 (by decide) (by decide)))) (core_ne k)

variable {k : ℕ} (a : Weight .E₇ k) (ha : a.val = ![1,1,0,0,0,0,0])

include ha

theorem ratio_eq (i : Fin 4) :
    letter k a.val 0 / letter k a.val (row i) = ratio (v k) i := by
  rw [letter_eq,letter_eq,← zpow_sub₀ (v_ne_zero k),ha]
  have e : position ![1,1,0,0,0,0,0] 0 - position ![1,1,0,0,0,0,0] (row i) =
      (![0,12,14,18] i : ℕ) := by revert i; decide +kernel
  rw [e,zpow_natCast]
  fin_cases i <;> simp [ratio]

theorem value_eq (x : Weight .E₇ (k+1)) (i : Fin 4) (h : x.degree = a.degree + eps (row i)) :
    v k ^ 35 * (∑ j, y k x.val j) = value (v k) i := by
  rw [value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨e,b⟩ := exponent_eq i j
  have hp := position_shift a x _ h j
  rw [ha] at hp
  have h₁ : 35 + position x.val j = (exponent i j : ℤ) := by omega
  have h₂ : 35 + -position x.val j = ((70-exponent i j : ℕ) : ℤ) := by omega
  rw [y,letter_eq,mul_add,← zpow_neg,← zpow_natCast _ 35,
    ← zpow_add₀ (v_ne_zero _),← zpow_add₀ (v_ne_zero _)]
  norm_num only [Nat.cast_ofNat]
  rw [h₁,h₂,zpow_natCast,zpow_natCast]

end Fork

variable {k : ℕ}
local notation "W" => Weight DynkinType.E₇ (k+1)

theorem fork_zero (a : Weight .E₇ k) (ha : a.val = ![1,1,0,0,0,0,0])
    (f R : W → ℂ)
    (hs : ∀ (x : W) (i : Fin 28), x.degree = a.degree + eps i →
      R x = letter k a.val 0 / letter k a.val i)
    (supp : ∀ x, f x ≠ 0 → ∃ i, (i=0 ∨ i=6 ∨ i=12 ∨ i=13) ∧ x.degree = a.degree + eps i)
    (ho : (1 : W → ℂ) ∈ tests f) (hR : R ∈ tests f)
    (hi : (fun x => (R x)⁻¹) ∈ tests f)
    (hp : (fun x : W => ∑ j, y k x.val j) ∈ tests f) (x : W) : f x = 0 := by
  refine four_tests a f R hs ho hR hi hp Fork.row ?_ ?_ _ _ _ (v k ^ 18) (v k ^ 35)
    (Fork.ratio_eq a ha) ?_ (Fork.value_eq a ha) (Fork.determinant k) x
  · intro i j
    revert i j
    decide +kernel
  · intro z hz
    obtain ⟨i,hj,h⟩ := supp z hz
    rcases hj with rfl|rfl|rfl|rfl
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · intro i
    have hv := v_ne_zero k
    fin_cases i <;> simp [Fork.ratio,Fork.inverse] <;> field_simp

end CatLib.WZW.TypeE7
