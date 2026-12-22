/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:10:12 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Green

/-! # Type B₂, odd wall nine, root-lattice alcove

In orthogonal coordinates the short roots have square length two.
The highest short root gives the strict wall 2a+3 < 9. In the root lattice
the dominant weights are the integral pairs a ≥ b ≥ 0.
-/

@[expose] public section
noncomputable section
namespace CatLib.OddBTwo
open SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {z : ℂ}

abbrev Weight := {p : Fin 3 × Fin 3 // p.2 ≤ p.1}

def x (v : Weight) : ℕ := v.val.1
def y (v : Weight) : ℕ := v.val.2

theorem alcove (a b : ℕ) :
    (∃ v : Weight, x v = a ∧ y v = b) ↔ b ≤ a ∧ 2*a+3 < 9 := by
  constructor
  · rintro ⟨⟨⟨i,j⟩,h⟩,rfl,rfl⟩
    change j ≤ i at h
    exact ⟨h,show 2*i.val+3 < 9 by omega⟩
  rintro ⟨h,l⟩
  exact ⟨⟨(⟨a,by omega⟩,⟨b,by omega⟩),h⟩,rfl,rfl⟩

def labels : Fin 6 ≃ Weight where
  toFun := ![⟨(0,0),by decide⟩,⟨(2,1),by decide⟩,⟨(1,1),by decide⟩,
    ⟨(2,2),by decide⟩,⟨(1,0),by decide⟩,⟨(2,0),by decide⟩]
  invFun v := ![![0,0,0],![4,2,0],![5,1,3]] v.val.1 v.val.2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    change j ≤ i at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (absurd h (by decide))

def casimir (v : Weight) := 2 * (x v * (x v + 3) + y v * (y v + 1))

/-- The common normalization of quantum integers cancels in the quotient. -/
def bracket (z : ℂ) (n : ℕ) := z^n - (z^n)⁻¹

def numerator (z : ℂ) (v : Weight) :=
  bracket z (2*x v+3) * bracket z (2*y v+1) *
    bracket z (2*(x v-y v)+2) * bracket z (2*(x v+y v)+4)

def denominator (z : ℂ) := bracket z 3 * bracket z 1 * bracket z 2 * bracket z 4

def dimension (z : ℂ) (v : Weight) := numerator z v / denominator z

theorem bracket_ne (h : IsPrimitiveRoot z 18) {n : ℕ} (a : 0 < n) (b : n < 9) :
    bracket z n ≠ 0 := by
  intro eq
  have t : z^(n*2) = 1 := by
    rw [pow_mul,sq]
    exact (congrArg (z^n * ·) (sub_eq_zero.mp eq)).trans
      (mul_inv_cancel₀ (pow_ne_zero _ (h.ne_zero (by decide))))
  have := h.dvd_of_pow_eq_one _ t
  omega

theorem denominator_ne (h : IsPrimitiveRoot z 18) : denominator z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (bracket_ne h (by decide) (by decide))
    (bracket_ne h (by decide) (by decide))) (bracket_ne h (by decide) (by decide)))
    (bracket_ne h (by decide) (by decide))

theorem reflect (h : IsPrimitiveRoot z 18) (a b : ℕ) (e : a+b=9) :
    bracket z a = bracket z b := by
  have p : z^a * z^b = -1 := by rw [← pow_add,e,(Green.root h).1]
  have ab : (z^a)⁻¹ = -z^b := inv_eq_of_mul_eq_one_right (by rw [mul_neg,p,neg_neg])
  have ba : (z^b)⁻¹ = -z^a := inv_eq_of_mul_eq_one_right (by rw [mul_neg,mul_comm,p,neg_neg])
  rw [bracket,bracket,ab,ba]
  ring

theorem periodic (h : IsPrimitiveRoot z 18) (a : ℕ) :
    bracket z (9+a) = -bracket z a := by
  simp only [bracket,pow_add,(Green.root h).1,neg_one_mul,inv_neg]
  ring

theorem twice (z : ℂ) (a : ℕ) :
    bracket z (a+a) = bracket z a * (z^a + (z^a)⁻¹) := by
  rw [bracket,bracket,pow_add,mul_inv_rev]
  ring

end CatLib.OddBTwo
