/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:09:20 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Standard

/-! # Seven entries of the last pentagons

Only these entries of the fourfold noninvertible product are needed for
uniqueness. Existence will follow from the known recoupling and its field
conjugates, which satisfy all entries of the pentagon.
-/

@[expose] public section
namespace CatLib.EvenE6.Coordinates
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

structure Equations (b p c x w y z : ℂ) : Prop where
  root : b ^ 2 = -1
  vacuum : 2 * (1+b) * c * w * x = p
  norm : 4 * (1+b) * c * w * x + 2 * p^2 = 1
  common : (1+b) * (c^2*p - w*x) = 0
  diagonal : 4 * (1+b) * w * x * y + 2 * p^2 = 0
  row : 2*x*((1+b)*c*(y+z)+p) = 0
  corner : x*((1+b)*c*(y+z)-y-b*z) = 0
  mixed : x*(2*(1+b)*z*(y-z)-1) = 0

theorem equations {b p c x w y z : ℂ} (hb : b ^ 2 = -1)
    (P : (family b p c x w y z).Pentagon) : Equations b p c x w y z := by
  refine ⟨hb,?_,?_,?_,?_,?_,?_,?_⟩
  · have a : c * x * w + (
      c * x * (b * w) + (c * x * (b * w) + (c * x * w + 0))) = p * 1 * 1 + 0 :=
      P 2 2 2 2 2 2 0 0 2 0 0 0 0 0 0
    linear_combination a
  · have a : p * 1 * p + (
      p * 1 * p + (
      x * c * w + (
      x * c * (b * w) + (
      x * (b * c) * w + (
      x * (-(b * c)) * (b * w) + (
      x * c * (b * w) + (
      x * c * w + (
      (-x) * (b * c) * (b * w) + ((-x) * (-(b * c)) * w + 0))))))))) = 1 * 1 * 1 + 0 :=
      P 2 2 2 2 0 0 2 0 2 0 0 0 0 0 0
    linear_combination a + 2*c*w*x * hb
  · have a : c * p * c + (c * p * (b * c) + 0) = x * w * 1 + (x * (b * w) * 1 + 0) :=
      P 2 2 2 2 2 2 0 2 0 0 0 0 0 0 0
    linear_combination a
  · have a : p * 1 * p + (
      p * 1 * p + (
      x * y * w + (
      x * y * (b * w) + (
      x * (b * y) * w + (
      x * (-(b * y)) * (b * w) + (
      x * y * (b * w) + (
      x * y * w + (
      (-x) * (b * y) * (b * w) + ((-x) * (-(b * y)) * w + 0))))))))) = 0 :=
      P 2 2 2 2 2 0 2 0 2 0 0 0 0 0 0
    linear_combination a + 2*w*x*y * hb
  · have a : p * 1 * x + (
      p * 1 * x + (
      x * c * y + (
      x * c * (b * z) + (
      x * (b * c) * y + (
      x * (-(b * c)) * (b * z) + (
      x * c * (b * y) + (
      x * c * z + (
      (-x) * (b * c) * (b * y) + ((-x) * (-(b * c)) * z + 0))))))))) = 0 :=
      P 2 2 2 2 0 0 2 2 2 0 0 0 0 0 0
    linear_combination a + (c*x*y + c*x*z) * hb
  · have a : c * x * y + (
      c * x * (b * z) + (c * x * (b * y) + (c * x * z + 0))) =
      x * y * 1 + (x * (b * z) * 1 + 0) :=
      P 2 2 2 2 2 2 0 2 2 0 0 0 0 0 0
    linear_combination a
  · have a : p * 0 * x + (
      x * z * y + (
      x * (-z) * (b * z) + (
      x * (b * z) * y + (
      x * (b * z) * (b * z) + (
      x * z * (b * y) + (
      x * (-z) * z + (
      (-x) * (b * z) * (b * y) + ((-x) * (b * z) * z + 0)))))))) = 1 * x * 1 + 0 :=
      P 2 2 2 2 2 0 2 2 2 0 0 0 0 0 1
    linear_combination a + (x*y*z - x*z^2) * hb

end CatLib.EvenE6.Coordinates
