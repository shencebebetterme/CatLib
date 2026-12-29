/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:45:52 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Small

/-!
# The negative sector over the fixed dimension two

For `w² = 3 + n w` and `3 ∣ n`, the discriminant `n² + 12` has exactly
one factor of three, whereas `t² + 4` has none. We prove the consequence
for codegrees by integral descent in the dimension lattice, without
choosing a square root or computing a conductor. Compare S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §10, p. 20.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem three_dvd {x t : ℤ} (h : (3 : ℤ) ∣ x^2 * (t^2 + 4)) : (3 : ℤ) ∣ x := by
  have e : ((x^2 * (t^2 + 4) : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast at e
  exact (by decide : ∀ x t : ZMod 3, x^2 * (t^2 + 4) = 0 → x = 0) _ _ e

private theorem descent {n t a b : ℤ} (hn : (3 : ℤ) ∣ n)
    (eq : a^2 * (t^2 + 4) = b^2 * (n^2 + 12)) : b = 0 := by
  obtain ⟨k,rfl⟩ := hn
  by_contra ne
  let P (m : ℕ) := ∃ x y : ℤ, y ≠ 0 ∧ y.natAbs = m ∧
    x^2 * (t^2 + 4) = y^2 * ((3*k)^2 + 12)
  have ex : ∃ m, P m := ⟨_,a,b,ne,rfl,eq⟩
  obtain ⟨x,y,ny,sz,h⟩ := Nat.find_spec ex
  obtain ⟨u,rfl⟩ := three_dvd (x := x) (t := t) (by
    rw [h]
    exact ⟨y^2 * (3*k^2 + 4),by ring⟩)
  have e : 3 * u^2 * (t^2 + 4) = y^2 * (3*k^2 + 4) := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination h
  have div : (3 : ℤ) ∣ y^2 * (0^2 + 4) :=
    ⟨u^2 * (t^2 + 4) - y^2 * k^2,by linear_combination -e⟩
  obtain ⟨v,rfl⟩ := three_dvd div
  have nv : v ≠ 0 := right_ne_zero_of_mul ny
  apply Nat.find_min ex (m := v.natAbs)
  · rw [← sz,Int.natAbs_mul]
    have pos := Int.natAbs_pos.mpr nv
    norm_num
    omega
  · refine ⟨u,v,nv,rfl,?_⟩
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by decide)
    linear_combination h

private theorem square_ratio {a t : ℤ} (h : a^2 * (t^2 + 4) = 9 * t^2) :
    t = 0 := by
  have lo : -2 ≤ a := by
    by_contra! ha
    have h9 : 9 ≤ a^2 := by nlinarith [sq_nonneg (a+3),show a ≤ -3 by omega]
    nlinarith [mul_nonneg (sub_nonneg.mpr h9) (sq_nonneg t)]
  have hi : a ≤ 2 := by
    by_contra! ha
    have h9 : 9 ≤ a^2 := by nlinarith [sq_nonneg (a-3),show 3 ≤ a by omega]
    nlinarith [mul_nonneg (sub_nonneg.mpr h9) (sq_nonneg t)]
  have z : t^2 = 0 := by interval_cases a <;> ring_nf at h <;> omega
  exact sq_eq_zero_iff.mp z

/-- Comparing the constant and linear coordinates first separates the
rational-square possibility from the ramified one. -/
private theorem negative_coordinates {n t a b : ℤ} (hn : (3 : ℤ) ∣ n)
    (p : (t^2 + 4)*(4*a^2 + 3*b^2) - t^2*(36 + 3*n^2) = 0)
    (q : (t^2 + 4)*(4*a*b + n*b^2) - t^2*(12*n + n^3) = 0) : t = 0 := by
  have u : 4*(t^2+4)*a * (3*b-n*a) = 0 := by linear_combination 3*q - n*p
  have pos : 4*(t^2+4) ≠ 0 := by positivity
  rcases mul_eq_zero.mp u with e|e
  · have ax := (mul_eq_zero.mp e).resolve_left pos
    subst a
    apply descent (t := t) (a := b) hn
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination p
  · apply square_ratio (a := a)
    apply mul_left_cancel₀ (show n^2+12 ≠ 0 by positivity)
    linear_combination 3*p - (t^2+4)*(3*b+n*a)*e

namespace Orbit
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {o : InvolutionOrbit C} (q : Orbit o)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

include q in
private theorem compare_negative {a b t n : ℤ} (hn : (3 : ℤ) ∣ n)
    (w : o.w^2 = 3 + (n : ℝ) * o.w)
    (eq : ((t : ℝ)^2 + 4) * (2*a + (b : ℝ) * o.w)^2 =
      (t : ℝ)^2 * (6 + (n : ℝ) * o.w)^2) : t = 0 := by
  let A := (t^2+4)*(4*a^2+3*b^2)-t^2*(36+3*n^2)
  let B := (t^2+4)*(4*a*b+n*b^2)-t^2*(12*n+n^3)
  have lin : (A : ℝ) + B * o.w = 0 := by
    unfold A B
    push_cast
    linear_combination eq - (((t:ℝ)^2+4)*(b:ℝ)^2-(t:ℝ)^2*(n:ℝ)^2)*w
  exact negative_coordinates (a := a) (b := b) hn (q.unique_linear lin).1
    (q.unique_linear lin).2

include q in
/-- The asymmetry of the moving orbit is impossible when three ramifies
in its discriminant. -/
theorem balanced_of_three (pu : IsPseudoUnitary C) {n : ℕ} (hn : 3 ∣ n)
    (z : o.z = 2) (w : o.w^2 = 3 + (n : ℝ) * o.w) :
    o.parameters.t = 0 := by
  let := Fintype.ofEquiv _ (rowEquiv o.rank)
  obtain ⟨⟨χ,h⟩⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card {χ : GrothendieckRing C →+* ℂ // ¬ o.Positive χ} by
      rw [(o.sector_sizes (row_card o.rank)).2]; decide)
  obtain ⟨x,y,r,e⟩ := o.quotient_expansion pu χ
  let t := o.parameters.t
  let a : ℤ := 3 - x - 2*r
  let b : ℤ := n - 2*y
  have neg : (dualCodegree χ - 4)^2 = 2 * (t : ℂ)^2 * (dualCodegree χ - 2) :=
    o.negative_codegree h
  let M : ℂ := x + (y : ℂ) * o.w + (r : ℂ) * o.z
  have p : ((t : ℂ)^2+4) * ((D : ℂ)-4*M)^2 = (t : ℂ)^2 * (D : ℂ)^2 := by
    rw [show (D : ℂ) = M * dualCodegree χ from e]
    linear_combination 4 * M^2 * neg
  have dim : D = 12 + 2 * (n : ℝ) * o.w := by
    rw [o.total]
    change 2 + o.z^2 + 2*o.w^2 = _
    rw [z,w]
    ring
  apply q.compare_negative (a := a) (b := b) (n := (n : ℤ))
    (by exact_mod_cast hn) (by simpa using w)
  have eq : ((t : ℝ)^2+4) * (D - 4 * (x + (y : ℝ) * o.w + (r : ℝ) * o.z))^2 =
      (t : ℝ)^2 * D^2 := by
    unfold M at p
    exact_mod_cast p
  rw [dim,z] at eq
  unfold a b
  push_cast
  change ((t : ℝ)^2+4) * _ = (t : ℝ)^2 * _
  linear_combination eq / 4

end Orbit
end CatLib.RankFive.InvolutionOrbit
