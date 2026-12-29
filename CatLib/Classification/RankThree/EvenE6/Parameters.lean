/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:12:34 +08:00
-/
module

public import CatLib.NumberTheory.PrimitiveAutomorphism
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # The four conjugate parameters of even E₆

The independent square-root choices form a single orbit. A primitive
twelfth root encodes both choices at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open scoped Classical

@[ext] structure Parameter where
  b : ℂ
  z : ℂ
  b_sq : b ^ 2 = -1
  z_sq : z ^ 2 = 3

namespace Parameter

def original : Parameter where
  b := Complex.I
  z := Real.sqrt 3
  b_sq := Complex.I_sq
  z_sq := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

variable (a : Parameter)

theorem b_ne : a.b ≠ 0 := by
  intro h
  have r := a.b_sq
  simp [h] at r

theorem z_ne : a.z ≠ 0 := by
  intro h
  have r := a.z_sq
  norm_num [h] at r

def signEquiv (v : ℂ) (h : v ≠ 0) : Bool ≃ {x : ℂ // x^2 = v^2} where
  toFun i := if i then ⟨-v,by rw [neg_sq]⟩ else ⟨v,rfl⟩
  invFun x := decide (x.val ≠ v)
  left_inv i := by
    have n : -v ≠ v := by
      intro e
      apply h
      linear_combination -e / 2
    cases i <;> simp [n]
  right_inv x := by
    obtain ⟨x,hx⟩ := x
    rcases eq_or_eq_neg_of_sq_eq_sq x v hx with rfl | rfl <;> simp
    exact Eq.symm

/-- First choose the sign of the imaginary unit, then that of the
square root of three. -/
def signs : Bool × Bool ≃ Parameter :=
  (Equiv.prodCongr (signEquiv original.b original.b_ne)
    (signEquiv original.z original.z_ne)).trans
    { toFun := fun p => ⟨p.1.1,p.2.1,p.1.2.trans original.b_sq,p.2.2.trans original.z_sq⟩
      invFun := fun p => (⟨p.b,p.b_sq.trans original.b_sq.symm⟩,
        ⟨p.z,p.z_sq.trans original.z_sq.symm⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Fintype Parameter := Fintype.ofEquiv _ signs

theorem card : Nat.card Parameter = 4 := (Nat.card_congr signs.symm).trans (by simp)

def root := (a.z + a.b) / 2

theorem cube : a.root ^ 3 = a.b := by
  unfold root
  linear_combination (a.z + 3*a.b)/8 * a.z_sq + (3*a.z + a.b)/8 * a.b_sq

theorem primitive : IsPrimitiveRoot a.root 12 := by
  have h : a.root ^ 6 = -1 := by
    rw [show 6 = 3*2 by decide,pow_mul,a.cube,a.b_sq]
  have d : orderOf a.root ∣ 12 := orderOf_dvd_of_pow_eq_one (by
    rw [show 12 = 6*2 by decide,pow_mul,h]
    norm_num)
  have ex : a.root ^ 4 ≠ 1 := by
    intro t
    rw [show 4 = 3+1 by decide,pow_succ,a.cube] at t
    unfold root at t
    have e : a.b * a.z = 3 := by linear_combination 2*t - a.b_sq
    have q := congrArg (· ^ 2) e
    rw [mul_pow,a.b_sq,a.z_sq] at q
    norm_num at q
  rw [IsPrimitiveRoot.iff_orderOf]
  have b : orderOf a.root < 13 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)
  rcases (show ∀ i : Fin 13, i.val ∣ 12 → i.val ∣ 6 ∨ i.val ∣ 4 ∨ i.val = 12
    by decide) ⟨_,b⟩ d with t|t|t
  · have j := orderOf_dvd_iff_pow_eq_one.mp (show orderOf a.root ∣ 6 from t)
    rw [h] at j
    norm_num at j
  · exact (ex (orderOf_dvd_iff_pow_eq_one.mp t)).elim
  · exact t

theorem conjugate (d : Parameter) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ a.b = d.b ∧ σ a.z = d.z := by
  obtain ⟨σ,u⟩ := a.primitive.exists_aut d.primitive
  have v : σ a.b = d.b := by rw [← a.cube,map_pow,u,d.cube]
  refine ⟨σ,v,?_⟩
  unfold root at u
  rw [map_div₀,map_add,map_ofNat,v] at u
  linear_combination 2 * u

def automorphism : ℂ ≃ₐ[ℚ] ℂ :=
  if a = original then AlgEquiv.refl else (original.conjugate a).choose

@[simp] theorem original_aut : original.automorphism = AlgEquiv.refl := ite_eq_left rfl

@[simp] theorem map_I : a.automorphism Complex.I = a.b := by
  by_cases e : a = original
  · subst a
    rw [original_aut]
    rfl
  · rw [automorphism,ite_eq_right e]
    exact (original.conjugate a).choose_spec.1

@[simp] theorem map_sqrt : a.automorphism (Real.sqrt 3 : ℝ) = a.z := by
  by_cases e : a = original
  · subst a
    rw [original_aut]
    rfl
  · rw [automorphism,ite_eq_right e]
    exact (original.conjugate a).choose_spec.2

end Parameter
end CatLib.EvenE6
