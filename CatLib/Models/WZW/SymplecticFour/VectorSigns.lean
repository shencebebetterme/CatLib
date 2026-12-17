/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:39:39 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.SpinData

/-! # Trace and sign calculation for the vector crossing
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour.Spin

open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


theorem twist_vector : vector.twist = q ^ 7 := by rw [twist_pow]; rfl
theorem twist_vac : empty.twist = 1 := by rw [twist_pow]; exact pow_zero q
theorem twist_wedge : wedge.twist = (ζ ^ 3)^2 := by rw [twist_pow, ← q_sq, ← pow_mul, ← pow_mul]; rfl
theorem twist_sym : sym.twist = (ζ ^ 4)^2 := by rw [twist_pow, ← q_sq, ← pow_mul, ← pow_mul]; rfl
theorem vector_sq : vector.twist ^ 2 = ζ ^ 7 := by
  rw [twist_vector, ← pow_mul, ← q_sq, ← pow_mul]

theorem dimV : dim vector = x + y + z := by
  rw [dim_eq, show coeff vector = (0,1,1,1) by decide]
  simp
theorem dimW : dim wedge = 2 + 2*x + y := by
  rw [dim_eq, show coeff wedge = (2,2,1,0) by decide]
  simp
theorem dimS : dim sym = 3 + 2*x + y := by
  rw [dim_eq, show coeff sym = (3,2,1,0) by decide]
  simp

theorem trace_eq :
    -1 + -(ζ ^ 3) * dim wedge + ζ ^ 4 * dim sym = ζ ^ 7 * dim vector := by
  rw [dimW, dimV, dimS]
  push_cast
  rw [x_eq, y_eq, z_eq]
  linear_combination (ζ^6 + ζ^5 + ζ^4 - 2*ζ^3 - 1) * ζ_eight

theorem skein_dim : ζ ^ 7 - 1 = (ζ ^ 4 - ζ ^ 3) * (1 + (dim vector : ℂ)) := by
  rw [dimV]
  push_cast
  rw [x_eq, y_eq, z_eq]
  linear_combination (ζ^3 - 1) * ζ_eight

theorem scaled_delta : δ * vector.twist = ζ ^ 4 - ζ ^ 3 := by
  rw [twist_vector, show q ^ 7 = q * ζ ^ 3 by rw [← q_sq]; ring, ← mul_assoc, δ_eq]
  ring

private theorem unique_signs {a b c t u v : ℂ}
    (na : ‖a‖ < ‖b‖) (nb : ‖b‖ < ‖c‖) (nz : a ≠ 0) (sum : a+b+c ≠ 0)
    (ht : t^2 = a^2) (hu : u^2 = b^2) (hv : v^2 = c^2) (e : t+u+v = a+b+c) :
    t = a ∧ u = b ∧ v = c := by
  have ab : a+b ≠ 0 := fun h ↦ na.ne (by rw [eq_neg_of_add_eq_zero_left h, norm_neg])
  have ac : a+c ≠ 0 := fun h ↦ (na.trans nb).ne (by rw [eq_neg_of_add_eq_zero_left h,norm_neg])
  have bc : b+c ≠ 0 := fun h ↦ nb.ne (by rw [eq_neg_of_add_eq_zero_left h,norm_neg])
  have n1 : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg a).trans_lt na)
  have n2 : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt nb)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ht with rfl|rfl <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hu with rfl|rfl <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hv with rfl|rfl
  · exact ⟨rfl,rfl,rfl⟩
  all_goals exfalso
  · apply n2; linear_combination -e / 2
  · apply n1; linear_combination -e / 2
  · apply bc; linear_combination -e / 2
  · apply nz; linear_combination -e / 2
  · apply ac; linear_combination -e / 2
  · apply ab; linear_combination -e / 2
  · apply sum; linear_combination -e / 2

theorem signs {a d f : ℂ}
    (ha : a ^ 2 = empty.twist) (hd : d ^ 2 = wedge.twist) (hf : f ^ 2 = sym.twist)
    (e : a + d * dim wedge + f * dim sym = vector.twist^2 * dim vector) :
    a = -1 ∧ d = -(ζ ^ 3) ∧ f = ζ ^ 4 := by
  have nw := Complex.ofReal_ne_zero.mpr (dim_pos wedge).ne'
  have ns := Complex.ofReal_ne_zero.mpr (dim_pos sym).ne'
  have nt : ‖ζ‖ = 1 := by simp [ζ, Complex.norm_exp]
  rw [vector_sq] at e
  obtain ⟨p,r,s⟩ := unique_signs (a := (-1 : ℂ)) (b := -(ζ ^ 3) * dim wedge)
    (c := ζ ^ 4 * dim sym) (t := a) (u := d * dim wedge) (v := f * dim sym)
    (by simp [norm_pow, nt, abs_of_pos (dim_pos _)]; rw [dimW]; linarith [x_pos,y_pos])
    (by simp [norm_pow, nt, abs_of_pos (dim_pos _)]; rw [dimW,dimS]; linarith)
    (by simp) (by
      rw [trace_eq]
      exact mul_ne_zero (pow_ne_zero _ (ζ_primitive.ne_zero (by decide)))
        (Complex.ofReal_ne_zero.mpr (dim_pos _).ne'))
    (by rw [ha, twist_vac]; norm_num) (by rw [mul_pow, hd, twist_wedge, mul_pow, neg_sq])
    (by rw [mul_pow, hf, twist_sym, mul_pow]) (e.trans trace_eq.symm)
  exact ⟨p,mul_right_cancel₀ nw r,mul_right_cancel₀ ns s⟩

end CatLib.WZW.SymplecticFour.Spin
