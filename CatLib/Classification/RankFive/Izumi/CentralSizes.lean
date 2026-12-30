/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:33:34 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralRestrictions

/-! # Exceptional restriction sizes in the Izumi–Xu center

Integrality applies to each Hopf character separately and to their sum.
The two conjugate sizes `3+2d`, `3+4d` must be tested together.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi.Profile
open Row

variable {L : Type*} [Fintype L] (p : Profile L)

private theorem divides {a b : ℤ} {z : ℝ} (hb : b ≠ 0) (h : IsIntegral ℤ (z : ℂ))
    (e : z = a / (b : ℝ)) : b ∣ a := by
  apply dvd_of_integral_div hb
  rw [e] at h
  exact_mod_cast h

private theorem integral_sum (z : L) (w : weight (p.row z) = -1) :
    IsIntegral ℤ ((mass / (2 * size (p.row z)) : ℝ) : ℂ) := by
  convert ((p.left_integral z).add (p.right_integral z)).neg using 1
  rw [← Complex.ofReal_add, ← Complex.ofReal_neg]
  congr 1
  unfold left right
  rw [w]
  push_cast
  ring

theorem not_doubled (z : L) (w : weight (p.row z) = -2) (δ : difference (p.row z) = 0)
    (a : light (p.row z) = 4) (m : heavy (p.row z) = 4) : False := by
  apply (by decide : ¬(2 : ℤ) ∣ 3)
  have h := (p.left_integral z).neg
  rw [← Complex.ofReal_neg] at h
  apply divides (by decide) h
  unfold left size mass
  rw [w,δ,a,m]
  push_cast
  have pos : 0 < 4 + 4 * heavyDim := by linarith [heavyDim_gt]
  have d : 0 < 1 + heavyDim := by linarith [heavyDim_gt]
  field_simp [pos.ne', d.ne']
  ring

theorem not_five (z : L) (w : weight (p.row z) = -1)
    (a : light (p.row z) = 5) (m : heavy (p.row z) = 5) : False := by
  apply (by decide : ¬(5 : ℤ) ∣ 6)
  apply divides (by decide) (p.integral_sum z w)
  unfold size mass
  rw [a,m]
  push_cast
  have pos : 0 < 5 + 5 * heavyDim := by linarith [heavyDim_gt]
  have d : 0 < 1 + heavyDim := by linarith [heavyDim_gt]
  field_simp [pos.ne', d.ne']
  ring

theorem not_even_pair (z t : L) (w : weight (p.row z) = -1) (v : weight (p.row t) = -1)
    (a : light (p.row z) = 3) (b : light (p.row t) = 3)
    (m : heavy (p.row z) = 2) (n : heavy (p.row t) = 4) : False := by
  apply (by decide : ¬(11 : ℤ) ∣ 48)
  apply divides (by decide)
    (show IsIntegral ℤ (((mass / (2 * size (p.row z)) + mass / (2 * size (p.row t))) : ℝ) : ℂ) from
      by rw [Complex.ofReal_add]; exact (p.integral_sum z w).add (p.integral_sum t v))
  unfold size mass
  rw [a,b,m,n]
  push_cast
  have pos : 0 < 3 + 2 * heavyDim := by linarith [heavyDim_gt]
  have pos' : 0 < 3 + 4 * heavyDim := by linarith [heavyDim_gt]
  field_simp [pos.ne',pos'.ne']
  field_simp [show 3 + heavyDim * 2 ≠ 0 by linarith,show 3 + heavyDim * 4 ≠ 0 by linarith]
  nlinarith [heavyDim_sq]

end CatLib.RankFive.Izumi.Profile
