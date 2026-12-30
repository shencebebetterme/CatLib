/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:57:34 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Matches

/-! # Weights of the two tetrahedral rotations -/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000


structure Cell where
  i : Copy
  j : Copy
  k : Copy
  l : Copy
  deriving DecidableEq

namespace Cell

def R (a : Cell) : Cell := ⟨a.j,a.l,a.k,a.i⟩
def S (a : Cell) : Cell := ⟨a.i,a.k,a.l,a.j⟩
noncomputable def val (M : Matrices) (t : ℂ) (a : Cell) : ℂ := M.cell t a.i a.j a.k a.l

end Cell

namespace Spectrum
open TwelfthRoot
variable (X : Spectrum)
local notation "π" => X.mate

def beforeR (a : Cell) : ℕ :=
  X.β (π a.k) + (X.w (π a.k) (π a.l) a.l + X.p (π a.l))
def afterR (a : Cell) : ℕ :=
  X.act (π a.k) a.i + (X.w (π a.k) a.i (π a.i) + X.p a.i) +
    (X.w a.i (π a.k) (π a.i) + X.w a.i a.j a.l)
def beforeS (a : Cell) : ℕ :=
  X.w a.i a.j (π a.j) + X.q (π a.j) + X.β a.i
def afterS (a : Cell) : ℕ :=
  X.act (π a.k) a.i + (X.w (π a.k) (π a.l) (π a.j) + X.w (π a.k) a.i a.k) +
    (X.w a.i (π a.k) a.k + X.q a.k)
def weightR (a : Cell) : ℕ := opposite (X.beforeR a) + X.afterR a
def weightS (a : Cell) : ℕ := opposite (X.beforeS a) + X.afterS a

def live (a : Cell) : Bool :=
  ((a.i.1 ^^ a.j.1) == (a.k.1 ^^ a.l.1)) &&
    ((X.χ (π a.k) + X.χ (π a.l)) % 12 ==
      (X.twist (π a.k) (π a.l) + X.twist a.i a.j + (X.χ a.i + X.χ a.j)) % 12)

private theorem phase_div {a b : ℕ} {x y : ℂ} (h : phase a * x = phase b * y) :
    x = phase (opposite a + b) * y := by
  rw [add,opposite_phase,mul_assoc,← h,inv_mul_cancel_left₀ (ne a)]

namespace Matches
variable {X} {M : Matrices} {t : ℂ} (u : X.Matches M t)
include u

theorem R (a : Cell) :
    a.val M t = phase (X.weightR a) * a.R.val M t := by
  apply phase_div
  simp only [beforeR,afterR,add,u.β,u.w,u.p,u.act,u.mate,Cell.val,Cell.R]
  rw [mul_assoc,u.normal.turnR]
  ac_rfl

theorem S (a : Cell) :
    a.val M t = phase (X.weightS a) * a.S.val M t := by
  apply phase_div
  apply mul_right_cancel₀ (mul_ne_zero (left_ne_zero_of_mul
    (u.normal.square.symm ▸ one_ne_zero) : t ≠ 0) u.normal.nz)
  simp only [beforeS,afterS,add,u.β,u.w,u.act,Cell.val,Cell.S]
  have e := u.normal.turnS a.i a.j a.k a.l
  rw [← u.mate a.j,← u.q,← u.q] at e
  simp only [u.mate] at e ⊢
  exact Eq.trans (by ac_rfl) (e.trans (by ac_rfl))

theorem live {a : Cell} (nz : a.val M t ≠ 0) : X.live a = true := by
  rw [Spectrum.live,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  change M.F a.i a.j (M.mate t a.k) (M.mate t a.l) ≠ 0 at nz
  refine ⟨u.normal.parity (k := M.mate t a.k) (l := M.mate t a.l) nz,phase_eq.mp ?_⟩
  simp only [add,u.slide,u.twist,u.mate]
  exact u.normal.slide_cell nz

end Matches
end Spectrum
end CatLib.RankFour.TwoDTwo
