/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:10:27 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Shape
public import CatLib.Classification.RankThree.EvenE6.Equations

/-! # Eliminating the remaining even E₆ pentagon parameters

The unit channel first determines the quadratic equation for the vacuum
entry. Two mixed equations determine the other two diagonal parameters.
A final comparison recovers the phase in the multiplicity-two block.
After the residual vertex rescaling, no further choices remain.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6.Coordinates
set_option maxHeartbeats 1000000

variable {b p c x w y z : ℂ}

def phaseValue (b p : ℂ) : ℂ := (-p + (p+1)*b) / 2

def canonical (b p : ℂ) : Coordinates :=
  let c := phaseValue b p
  family b p c 1 (c^2*p) (-p*c) (b*p*(1-c))

namespace Equations
variable (e : Equations b p c x w y z)
include e

theorem vacuum_quad : 2*p^2 + 2*p = 1 := by
  linear_combination e.norm - 2 * e.vacuum

theorem vacuum_ne : p ≠ 0 := by
  intro h
  have a := e.vacuum_quad
  simp [h] at a

theorem off_ne : x ≠ 0 := by
  intro h
  exact e.vacuum_ne (by rw [← e.vacuum,h,mul_zero])

theorem product : w*x = c^2*p := by
  have h : 1 + b ≠ 0 := by
    intro h
    exact e.vacuum_ne (by rw [← e.vacuum,h,mul_zero,zero_mul,zero_mul,zero_mul])
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.common).resolve_left h)).symm

theorem diagonal_eq : y = -p*c := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) e.vacuum_ne)
  linear_combination c * e.diagonal - 2*y * e.vacuum

private theorem row_eq : (1+b)*c*(y+z)+p = 0 :=
  (mul_eq_zero.mp e.row).resolve_left (mul_ne_zero (by norm_num) e.off_ne)

theorem other_eq : z = b*p*(1-c) := by
  have a := (mul_eq_zero.mp e.corner).resolve_left e.off_ne
  have t : y + b*z + p = 0 := by linear_combination e.row_eq - a
  rw [e.diagonal_eq] at t
  linear_combination -b * t + z * e.root

theorem phase_eq : c = phaseValue b p := by
  have r := e.row_eq
  have u := sub_eq_zero.mp ((mul_eq_zero.mp e.mixed).resolve_left e.off_ne)
  rw [e.diagonal_eq,e.other_eq] at r u
  have q : -2*b*c^2 + (b-1)*c + 1 = 0 := by
    apply mul_left_cancel₀ e.vacuum_ne
    linear_combination r - (c-c^2)*p * e.root
  have a : (2*b+4-4*(1+b)*c)*p^2 = 1 := by
    linear_combination u + (2*b*(c-1)^2-2*(c-1))*p^2 * e.root + 2*p^2 * q
  have d : (4*p+6)*p^2 = 1 := by
    linear_combination (2*p+1) * e.vacuum_quad
  have t := mul_right_cancel₀ (pow_ne_zero 2 e.vacuum_ne) (a.trans d.symm)
  unfold phaseValue
  linear_combination -(1-b)/8 * t + (c/2-1/4) * e.root

theorem unique (h : x = 1) : family b p c x w y z = canonical b p := by
  have hw := e.product
  rw [h,mul_one] at hw
  rw [hw,e.diagonal_eq,e.other_eq,e.phase_eq,h]
  rfl

end Equations

variable {s : Coordinates}

theorem Small.equations (h : s.Small b) (P : s.Pentagon) :
    Equations b (s.M 0 0) (s.D 0 0) (s.M 0 2) (s.M 2 0) (s.M 2 2) (s.M 2 3) := by
  apply Coordinates.equations (h.square P)
  rw [← h.shape P]
  exact P

theorem Normal.determined (h : s.Normal) (P : s.Pentagon) (m : IsUnit s.M)
    (nz : s.M 0 0 ≠ 0) :
    s = canonical (s.B 1 0) (s.M 0 0) := by
  have f := h.toStandard.small P m nz
  exact (f.shape P).trans ((f.equations P).unique h.offDiagonal)

end CatLib.EvenE6.Coordinates
