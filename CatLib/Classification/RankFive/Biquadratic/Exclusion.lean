/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:18:13 +08:00
-/
module

public import CatLib.Classification.RankFive.Biquadratic.Soundness

/-!
# Excluding the biquadratic obstruction to descent

The outward-rounded test leaves three tuples at signed codegree four.
The integer translate constraints exclude each one. This avoids a
ramification calculation and uses the uniform Fourier bounds even at
signed codegree four.

Compare S. Palcoux, *Grothendieck rings of complex fusion categories:
rank 5*, hexagon:2611.00986v3, §6.3, pp. 11–12.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Biquadratic
set_option maxHeartbeats 650000

variable {f g r A u v w : ℕ} {a b c : ℝ} {q α : Fin 4 → ℝ}

private theorem conflict (e : Spectrum 4 4 1 A u v w a b c) (d : ℕ)
    (left : 708/1000*a + 2*d < gap 4 4 A) (right : 578/1000*c < gap 4 4 A)
    (apart : (gap 4 4 A - 2)*(c-b) < 2*(d+1 : ℝ)*c) : False := by
  obtain ⟨n,m,h1,h3,le⟩ := e.integral
  have nd : d < n := by exact_mod_cast (show (d : ℝ) < n by linarith)
  have mm : 1 ≤ m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have nd' : (d : ℝ)+1 ≤ n := by exact_mod_cast nd
  have mm' : (1 : ℝ) ≤ m := by exact_mod_cast mm
  have pos := (e.pos.trans e.ab).trans e.bc
  nlinarith only [le,apart,mul_le_mul_of_nonneg_right nd' pos.le,
    mul_le_mul_of_nonneg_right mm' (sub_nonneg.mpr e.bc.le)]

private theorem residual_impossible (e : Spectrum g g 1 A u v w a b c)
    (res : residual g A u v w = true) : False := by
  have ap := e.pos
  have bp := ap.trans e.ab
  have cp := bp.trans e.bc
  have au := e.au
  have bv := e.bv
  have cw := e.cw
  simp only [residual,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,or_assoc] at res
  rcases res with ⟨rfl,h|h|h⟩ <;> rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
  · norm_num at au bv cw
    have x : a < 11 := by nlinarith
    have y : 11 < b := by nlinarith
    have z : c < 15 := by nlinarith
    apply conflict e 0 <;> norm_num [gap] <;> linarith only [x,y,z]
  · norm_num at au bv cw
    have x : a < 17 := by nlinarith
    have y : 50/3 < b := by nlinarith
    have z : c < 24 := by nlinarith
    apply conflict e 1 <;> norm_num [gap] <;> linarith only [x,y,z]
  · norm_num at au bv cw
    have x : a < 19 := by nlinarith
    have y : 39/2 < b := by nlinarith
    have z : c < 23 := by nlinarith
    apply conflict e 0 <;> norm_num [gap] <;> linarith only [x,y,z]

/-- A biquadratic field cannot satisfy the quartic descent obstruction. -/
theorem Data.impossible (h : Data f g r A q α) : False := by
  obtain ⟨u,v,w,a,b,c,e⟩ := h.spectrum
  obtain ⟨rfl,rfl,k⟩ := h.cutoff e
  exact residual_impossible e (e.residual_of h k)

end CatLib.RankFive.Biquadratic
