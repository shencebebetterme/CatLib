/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:17:43 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFPhase

/-! # A four-by-four determinant for the F₄ vector square

Subtracting the diagonal row reduces the determinant to three columns,
given by the twist ratio, inverse twist ratio and short-root character.
A factorization into cyclotomic factors proves nonvanishing at all
positive levels, including level one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF.VectorSquare
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def value (q : ℂ) (p : Fin 12 → ℕ) : ℂ := 2 + ∑ j, (q ^ p j + (q ^ p j)⁻¹)

def base : Fin 12 → ℕ := ![13,11,10,8,6,7,5,5,3,3,2,1]
def row₀ : Fin 12 → ℕ := ![15,12,11,9,7,8,6,5,4,3,3,1]
def row₁ : Fin 12 → ℕ := ![14,13,11,9,7,7,5,6,3,4,1,2]
def row₇ : Fin 12 → ℕ := ![13,12,11,9,5,8,4,7,2,3,1,1]

def det (q r g : ℂ) : ℂ :=
  let d₀ := q^14 - 1
  let d₁ := q^12 - 1
  let e₀ := (q^14)⁻¹ - 1
  let e₁ := (q^12)⁻¹ - 1
  let h₀ := value q row₀ - value q base
  let h₁ := value q row₁ - value q base
  (d₀ * e₁ - d₁ * e₀) * (g - value q base) -
    (h₀ * e₁ - h₁ * e₀) * (r - 1) - (d₀ * h₁ - d₁ * h₀) * (r⁻¹ - 1)

theorem det_base (q : ℂ) : det q 1 (value q base) = 0 := by simp [det]
theorem det_zero (q : ℂ) : det q (q^14) (value q row₀) = 0 := by unfold det; ring
theorem det_one (q : ℂ) : det q (q^12) (value q row₁) = 0 := by unfold det; ring

private theorem factor (q : ℂ) (hq : q ≠ 0) :
    q^28 * (q+1) * det q (q^6) (value q row₇) =
      (q^14-1) * (q^12-1) * (q^8-1) * (q^6-1)^2 * (q^2-1)^2 * (q^7+1) := by
  simp [det,value,base,row₀,row₁,row₇,Fin.sum_univ_succ]
  field_simp
  ring

theorem det_seven {k : ℕ} (hk : 1 ≤ k) :
    det (v k) (v k ^ 6) (value (v k) row₇) ≠ 0 := by
  have h (m : ℕ) (hm : 0 < m) (hu : m ≤ 14) : v k ^ m - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact (v_primitive k).pow_ne_one_of_pos_of_lt hm.ne' (by
      rw [shiftedLevel,dualCoxeter_F₄]; omega)
  have hs : v k ^ 7 + 1 ≠ 0 := by
    intro e
    apply h 14 (by decide) le_rfl
    rw [show 14 = 7*2 from rfl, pow_mul, eq_neg_of_add_eq_zero_left e]
    norm_num
  intro e
  have he := factor _ (v_ne_zero k)
  rw [e, mul_zero] at he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (h 14 (by decide) le_rfl) (h 12 (by decide) (by decide)))
    (h 8 (by decide) (by decide))) (pow_ne_zero _ (h 6 (by decide) (by decide))))
    (pow_ne_zero _ (h 2 (by decide) (by decide)))) hs) he.symm

end CatLib.WZW.TypeF.VectorSquare
