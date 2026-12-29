/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:52:00 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Coordinates
public import CatLib.GroupTheory.FiniteAssociators
public import CatLib.GroupTheory.Cocycle3
public import CatLib.GroupTheory.AssociatorNormalization

/-! # A gauge test on the Klein four group

The restrictions to the three order-two subgroups determine a normalized
associator class over any coefficient group admitting square roots. We fix
a gauge on three pairs, use six remaining pairs to kill six specified
values, and propagate those values by the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Klein

variable {A : Type*} [CommGroup A]

private theorem xx : x * x = 1 := rfl
private theorem xy : x * y = z := rfl
private theorem xz : x * z = y := rfl
private theorem yx : y * x = z := rfl
private theorem yy : y * y = 1 := rfl
private theorem yz : y * z = x := rfl
private theorem zx : z * x = y := rfl
private theorem zy : z * y = x := rfl
private theorem zz : z * z = 1 := rfl

attribute [local simp] xx xy xz yx yy yz zx zy zz

/-- Six off-diagonal entries and the restrictions to the three cyclic
subgroups determine all twenty-seven normalized entries by the pentagon. -/
private theorem propagate {w : Klein → Klein → Klein → A}
    (h : IsAssociatorCocycle w) (u : IsNormalizedAssociator w)
    (d : ∀ g, w g g g = 1)
    (hxxy : w x x y = 1)
    (hxyx : w x y x = 1)
    (hxyy : w x y y = 1)
    (hyxx : w y x x = 1)
    (hyxz : w y x z = 1)
    (hyyz : w y y z = 1) : ∀ a b c, w a b c = 1 := by
  have hxxz : w x x z = 1 := by simpa [u.left, d, u.middle, hxxy] using h x x x y
  have hxzx : w x z x = 1 := by simpa [u.left, hxxz, hxxy, hxyx] using (h x x y x).symm
  have hxzy : w x z y = 1 := by simpa [u.left, u.right, hxxy, hxyy] using (h x x y y).symm
  have hzxx : w z x x = 1 := by simpa [u.right, hxyx, hxzx, hyxx] using h x y x x
  have hzyy : w z y y = 1 := by simpa [u.right, hxyy, u.middle, d] using h x y y y
  have hzyz : w z y z = 1 := by simpa [hxyx, hxyy, u.middle, hyyz] using h x y y z
  have hzxy : w z x y = 1 := by simpa [hyxz, hyxx, u.middle, hxxy] using h y x x y
  have hzzy : w z z y = 1 := by simpa [hyxx, hyxz, d, hxzy] using h y x z y
  have hxzz : w x z z = 1 := by simpa [d, u.right, hyxz, hyyz] using (h y x z z).symm
  have hyyx : w y y x = 1 := by simpa [u.left, hyyz, d, u.middle] using (h y y y x).symm
  have hyzx : w y z x = 1 := by simpa [u.left, d, hyyz, hyxx] using (h y y z x).symm
  have hyzz : w y z z = 1 := by simpa [u.left, u.right, hyyz, hyxz] using (h y y z z).symm
  have hxyz : w x y z = 1 := by simpa [hyyz, hzxx, hzxy, d] using (h z x y z).symm
  have hzxz : w z x z = 1 := by simpa [hyzz, u.right, hzyz, hxzz] using (h z x z z).symm
  have hzyx : w z y x = 1 := by simpa [hxxz, hzyy, d, hyxz] using (h z y x z).symm
  have hyzy : w y z y = 1 := by simpa [hxzy, hzyx, hzyz, hzxy] using (h z y z y).symm
  have hzzx : w z z x = 1 := by simpa [u.left, u.right, hzyx, hzxx] using (h z z x x).symm
  have hyxy : w y x y = 1 := by simpa [hzxy, hxyz, hxyx, hxzy] using (h x y x y).symm
  intro a b c
  rcases cases a with rfl|rfl|rfl|rfl <;>
    rcases cases b with rfl|rfl|rfl|rfl <;>
    rcases cases c with rfl|rfl|rfl|rfl <;> first | apply u.left | apply u.middle | apply u.right | apply d | assumption

/-- The three entries `j(x,x), j(x,y), j(y,y)` are set to one. -/
private def gauge (ω : Klein → Klein → Klein → A) (t : A) (a b : Klein) : A :=
  if a = x then if b = z then ω x x y else 1
  else if a = y then if b = x then t else if b = z then ω y y z / t else 1
  else if a = z then
    if b = x then (ω y x x * t)⁻¹ else if b = y then (ω x y y)⁻¹
    else if b = z then ω x x y / (t * ω y x z) else 1
  else 1

variable {ω η : Klein → Klein → Klein → A}
  (h : IsAssociatorCocycle ω) (u : IsNormalizedAssociator ω)
  (roots : ∀ a : A, ∃ t, t ^ 2 = a)
include h u roots in
/-- Trivial restrictions to all cyclic subgroups give an explicit coboundary
after one extraction of a square root. -/
theorem exists_cochain (d : ∀ g, ω g g g = 1) : ∃ j, ω = associatorCoboundary j := by
  obtain ⟨t,ht⟩ := roots (ω x y x / (ω x x y * ω y x x))
  let j := gauge ω t
  have left : ∀ a, j 1 a = 1 := by intro a; rcases cases a with rfl|rfl|rfl|rfl <;> rfl
  have right : ∀ a, j a 1 = 1 := by intro a; rcases cases a with rfl|rfl|rfl|rfl <;> rfl
  let w a b c := ω a b c / associatorCoboundary j a b c
  have hw : IsAssociatorCocycle w := h.div_coboundary j
  have norm : IsNormalizedAssociator w := hw.normalized_of_middle (by
    simp [w,associatorCoboundary,u.middle,left,right])
  have diag (g) : w g g g = 1 := by
    have hg : g*g = 1 := (sq g).symm.trans (square g)
    simp [w,d,associatorCoboundary,hg,left,right]
  have vanish (a b c) (e : ω a b c = associatorCoboundary j a b c) : w a b c = 1 := div_eq_one.mpr e
  suffices p : ∀ a b c, w a b c = 1 from
    ⟨j,funext fun a => funext fun b => funext fun c => div_eq_one.mp (p a b c)⟩
  refine propagate hw norm diag (vanish _ _ _ ?_) (vanish _ _ _ ?_) (vanish _ _ _ ?_)
    (vanish _ _ _ ?_) (vanish _ _ _ ?_) (vanish _ _ _ ?_)
  · change ω x x y = 1 * ω x x y / (1 * 1)
    simp
  · change ω x y x = t * ω x x y / ((ω y x x * t)⁻¹ * 1)
    rw [mul_one, div_inv_eq_mul, show t * ω x x y * (ω y x x * t) =
      t ^ 2 * (ω x x y * ω y x x) by rw [sq]; ac_rfl, ht, div_mul_cancel]
  · change ω x y y = 1 * 1 / ((ω x y y)⁻¹ * 1)
    simp
  · change ω y x x = 1 * 1 / ((ω y x x * t)⁻¹ * t)
    simp
  · change ω y x z = ω x x y * 1 / (ω x x y / (t * ω y x z) * t)
    rw [mul_one, div_mul_eq_mul_div, eq_div_iff_mul_eq', ← mul_div_assoc, div_eq_iff_eq_mul]
    ac_rfl
  · change ω y y z = ω y y z / t * t / (1 * 1)
    simp

include h u roots in
/-- A complete gauge test in fixed Klein coordinates. -/
theorem cohomologous_iff (h' : IsAssociatorCocycle η) (u' : IsNormalizedAssociator η) :
    AssociatorCohomologous ω η ↔ ∀ g, ω g g g = η g g g := by
  constructor
  · rintro ⟨j,hj⟩ g
    have e := hj g 1 g
    rw [u.middle, u'.middle, one_mul, associatorCoboundary, one_mul, mul_one,
      eq_div_iff_mul_eq', one_mul, mul_comm (j 1 g), mul_right_inj] at e
    have gg : g*g = 1 := (sq g).symm.trans (square g)
    rw [hj g g g,associatorCoboundary,gg,e,mul_comm (j g g),div_self',mul_one]
  · intro d
    have hc := h.mul h'.inv
    have norm : IsNormalizedAssociator (ω * η⁻¹) :=
      hc.normalized_of_middle (by simp [u.middle,u'.middle])
    obtain ⟨j,hj⟩ := exists_cochain hc norm roots (by simp [d])
    refine ⟨j,fun a b c => ?_⟩
    rw [← hj]
    simp [mul_left_comm]

end CatLib.LowRankPointed.Klein
