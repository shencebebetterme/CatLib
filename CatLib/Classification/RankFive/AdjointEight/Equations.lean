/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:59:50 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEight.Coordinates

/-!
# The nine remaining pentagons at adjoint level eight

Use the rotation constraint first, so `v = c`. The two different
vacuum blocks and the pentagon containing the invertible label control
the last two parameters. All coefficients, including those of the
vanishing short paths, come from the normalized pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open FSymbol.Five Cube
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

structure Equations (b c w x y z l d : ℂ) : Prop where
  first : 0 = w + y
  second : w = x * w + w * y
  third : 1 = w * w + z
  fourth : 0 = c * c + (w * c + b * c⁻¹ * l * (b⁻¹ * c ^ 2))
  fifth : 0 = c + (x * w + w * l)
  generator : 1 = c * c + (c + b⁻¹ * c ^ 2)
  middle : 1 = b * c⁻¹ * c + (z⁻¹ * (c * z) + b * c⁻¹ * c)
  square : z⁻¹ = z⁻¹ * (w * z⁻¹) * (w * z⁻¹)
  outer : 0 = y * z⁻¹ * (b * c⁻¹ * w) * w + b * c⁻¹ * w * (w * d)

theorem Fixed.equations {P : Data} (h : Fixed P) (hP : Rigid P) :
    Equations (b P) (c P) (w P) (x P) (y P) (z P) (l P) (d P) := by
  have h111101 := h.pivot 111101 110 (by decide +kernel)
  have h111102 := h.pivot 111102 121 (by decide +kernel)
  have h111110 : P.val 111110 = c P := h.v_eq hP
  have h111212 := h.pivot 111212 111 (by decide +kernel)
  have h121011 := h.pivot 121011 211 (by decide +kernel)
  have h111011 := h.entry hP 111011 (0,0,0,0,0,0,0) (by decide +kernel)
  have h111112 := h.entry hP 111112 (0,0,1,0,0,0,0) (by decide +kernel)
  have h111120 := h.entry hP 111120 (-1,2,0,0,0,0,0) (by decide +kernel)
  have h112112 := h.entry hP 112112 (0,0,0,0,0,0,0) (by decide +kernel)
  have h112202 := h.entry hP 112202 (0,0,0,0,-1,0,0) (by decide +kernel)
  have h121112 := h.entry hP 121112 (0,0,0,0,0,0,0) (by decide +kernel)
  have h121211 := h.entry hP 121211 (1,-1,0,0,0,1,0) (by decide +kernel)
  have h123121 := h.entry hP 123121 (0,0,1,0,0,0,0) (by decide +kernel)
  have h123131 := h.entry hP 123131 (0,0,1,0,0,0,1) (by decide +kernel)
  have h124222 := h.entry hP 124222 (0,0,1,0,-1,0,0) (by decide +kernel)
  have h211012 := h.entry hP 211012 (0,0,0,0,0,0,0) (by decide +kernel)
  have h211210 := h.entry hP 211210 (0,1,0,0,0,0,0) (by decide +kernel)
  have h211220 := h.entry hP 211220 (0,1,0,0,1,0,0) (by decide +kernel)
  have h211230 := h.entry hP 211230 (0,1,0,0,0,0,0) (by decide +kernel)
  have h212112 := h.entry hP 212112 (0,0,0,1,-1,0,0) (by decide +kernel)
  have h212113 := h.entry hP 212113 (1,-1,0,0,0,0,0) (by decide +kernel)
  have h221012 := h.entry hP 221012 (0,0,0,0,0,0,0) (by decide +kernel)
  have h221101 := h.entry hP 221101 (1,-1,0,0,0,0,0) (by decide +kernel)
  have h221102 := h.entry hP 221102 (0,0,0,0,-1,0,0) (by decide +kernel)
  have h221103 := h.entry hP 221103 (1,-1,0,0,0,0,0) (by decide +kernel)
  have h223311 := h.entry hP 223311 (1,-1,1,0,0,0,0) (by decide +kernel)
  have h231012 := h.entry hP 231012 (0,0,0,0,0,0,0) (by decide +kernel)
  have h233311 := h.entry hP 233311 (0,0,1,0,0,0,0) (by decide +kernel)
  simp only [monomial,zpow_neg,zpow_ofNat,pow_zero,pow_one,one_mul,mul_one]
    at h111011 h111112 h111120 h112112 h112202 h121112 h121211 h123121
       h123131 h124222 h211012 h211210 h211220 h211230 h212112 h212113
       h221012 h221101 h221102 h221103 h223311 h231012 h233311
  constructor
  · have a : P.val 0 * P.val 0 =
      P.val 111101 * P.val 111112 * P.val 111212 +
        (P.val 111102 * P.val 121112 * P.val 111222 + 0) :=
        P.sparse 111110122
    rw [h111101, h111102, h111112, h111212, h121112] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 111112 * P.val 112112 =
      P.val 111111 * P.val 111112 * P.val 111212 +
        (P.val 111112 * P.val 121112 * P.val 111222 + 0) :=
        P.sparse 111111122
    rw [h111112, h111212, h112112, h121112] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 1 * P.val 111102 =
      P.val 111101 * P.val 111112 * P.val 111211 +
        (P.val 111102 * P.val 121112 * P.val 111221 + 0) :=
        P.sparse 111110112
    rw [h111101, h111102, h111112, h121112] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 0 * P.val 0 =
      P.val 111100 * P.val 1 * P.val 111100 +
        (P.val 111101 * P.val 111211 * P.val 111110 +
        (P.val 111102 * P.val 121211 * P.val 111120 + 0)) :=
        P.sparse 111120101
    rw [h111101, h111102, h111110, h111120, h121211] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 0 * P.val 0 =
      P.val 111110 * P.val 1 * P.val 111102 +
        (P.val 111111 * P.val 111011 * P.val 111112 +
        (P.val 111112 * P.val 121011 * P.val 111122 + 0)) :=
        P.sparse 111101121
    rw [h111011, h111102, h111110, h111112, h121011] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 1 * P.val 1 =
      P.val 111100 * P.val 1 * P.val 111100 +
        (P.val 111101 * P.val 111011 * P.val 111110 +
        (P.val 111102 * P.val 121011 * P.val 111120 + 0)) :=
        P.sparse 111100101
    rw [h111011, h111101, h111102, h111110, h111120, h121011] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 1 * P.val 1 =
      P.val 221101 * P.val 211012 * P.val 211210 +
        (P.val 221102 * P.val 221012 * P.val 211220 +
        (P.val 221103 * P.val 231012 * P.val 211230 + 0)) :=
        P.sparse 221100102
    rw [h211012, h211210, h211220, h211230, h221012, h221101, h221102, h221103, h231012] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 1 * P.val 112202 =
      P.val 112202 * P.val 124222 * P.val 124222 + 0 :=
        P.sparse 112420222
    rw [h112202, h124222] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a
  · have a : P.val 0 * P.val 0 =
      P.val 212112 * P.val 223311 * P.val 123121 +
        (P.val 212113 * P.val 233311 * P.val 123131 + 0) :=
        P.sparse 212331111
    rw [h123121, h123131, h212112, h212113, h223311, h233311] at a
    simpa only [Solution.val_one,Solution.val_zero,mul_zero,one_mul,mul_one,add_zero] using a

end CatLib.RankFive.AdjointEight
