/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:05:17 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Orbits
public import CatLib.Classification.RankFour.TwoDTwo.ContractProof
public import CatLib.NumberTheory.TwelfthRoots.Cancellation

/-! # Exact polynomial rows for the four-channel pentagon

For any realization these polynomials vanish at its tetrahedral
coefficients and its signed vacuum. No converse statement about
arbitrary zero sets is used.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000


namespace Spectrum
open TwelfthRoot
variable (X : Spectrum)

def slot (a : Cell) : Poly :=
  if X.support a.base then Poly.var (X.weight a a.route) a.base.code else 0

/-- Ground the channel number before evaluating the rotation table, so
occurrences with different label expressions share the same entry. -/
def lookup : ℕ → Poly
  | 0 => X.slot (Cell.ofCode 0)
  | n+1 => X.slot (Cell.ofCode (n+1))

theorem lookup_code (a : Cell) : X.lookup a.code = X.slot a := by
  have v : ∀ n, X.lookup n = X.slot (Cell.ofCode n) := by rintro (_|_) <;> rfl
  rw [v,Cell.ofCode_code]

def symbol (i j k l : Copy) : Poly := X.lookup (Cell.code ⟨i,j,X.mate k,X.mate l⟩)
def channels : Channels Poly where
  mate := X.mate
  C := Poly.atom (minus X.transpose) 1
  p i := Poly.atom (X.p i) 0
  q i := Poly.atom (X.q i) 1
  β i := Poly.atom (X.β i) 0
  e g := Poly.atom (X.e g) 0
  w i j k := Poly.atom (X.w i j k) 0
  act i j := Poly.atom (X.act i j) 0
  F := X.symbol

def row (e : Contraction) : Poly :=
  let v := X.channels.contract e
  v.1 - v.2

noncomputable section

def value (M : Matrices) (t : ℂ) (n : ℕ) : ℂ := (Cell.ofCode n).val M t
def read (M : Matrices) (t : ℂ) : Poly → ℂ := Poly.eval (t * M.C) (value M t)

namespace Matches
variable {X} {M : Matrices} {t : ℂ} (u : X.Matches M t)
include u

theorem quadratic : t * M.C * (t * M.C) + 4 * (t * M.C) = 1 := by
  rw [mul_mul_mul_comm,u.normal.square,one_mul,← mul_assoc,u.normal.vacuum]

theorem symbol (i j k l : Copy) : read M t (X.symbol i j k l) = M.F i j k l := by
  let a : Cell := ⟨i,j,X.mate k,X.mate l⟩
  have w : a.val M t = M.F i j k l := by
    simp only [a,Cell.val,Matrices.cell,u.mate,Matrices.mate_mate]
  rw [← w,u.reduce a,Spectrum.symbol,lookup_code]
  change read M t (if X.support a.base then Poly.var (X.weight a a.route) a.base.code else 0) = _
  split <;> simp [read,value]

theorem map_channels : X.channels.map (read M t) = M.channels t := by
  simp only [Channels.map,Spectrum.channels,Matrices.channels,Channels.mk.injEq]
  refine ⟨funext u.mate,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [read,Poly.eval_atom,u.transpose,pow_one,← mul_assoc,u.normal.square,one_mul]
  · funext i; simp [read,u.p]
  · funext i; simp only [read,Poly.eval_atom,pow_one,u.q]
  · funext i; simp [read,u.β]
  · funext i; simp [read,u.e]
  · funext i j k; simp [read,u.w]
  · funext i j; simp [read,u.act]
  exact funext fun i => funext fun j => funext fun k => funext fun l => u.symbol i j k l

theorem row (e : Contraction) : read M t (X.row e) = 0 := by
  have q := X.channels.map_contract (read M t) (Poly.eval_zero _ _)
    (Poly.eval_add _ _) (Poly.eval_mul _ _) e
  rw [u.map_channels] at q
  have r := congrArg Prod.fst q
  have s := congrArg Prod.snd q
  unfold Spectrum.row
  rw [show ∀ x y, read M t (x-y) = read M t x - read M t y from Poly.eval_sub _ _]
  exact sub_eq_zero.mpr (r.trans ((u.normal.contract e).trans s.symm))

end Matches
end
end Spectrum
end CatLib.RankFour.TwoDTwo
