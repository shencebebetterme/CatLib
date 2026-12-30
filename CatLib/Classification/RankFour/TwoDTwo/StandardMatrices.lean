/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:26:48 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.StandardValues

/-! # The standardized 2D2 matrices are determined by the vacuum coefficient

Tetrahedral rotations reduce the surviving recoupling coefficients to
twelve cells. After the two remaining scalings have been fixed, the ten
identities between these cells determine all of them.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

namespace Spectrum
open TwelfthRoot
open scoped Classical

variable {M : Matrices} {t : ℂ} {X : Spectrum}


structure Standardized (M : Matrices) : Prop where
  spec : standard.Matches M 1
  first : value M 1 10 = 1
  second : value M 1 15 = 1

namespace Standardized
variable {N : Matrices} (u : Standardized M) (v : Standardized N)
include u

theorem cell95 : value M 1 95 = -(1 + M.C)/8 := by
  simpa only [u.first,one_mul] using u.spec.cell10

theorem cell90 : value M 1 90 = -(1 + M.C)/8 := by
  simpa only [u.second,one_mul] using u.spec.cell15

private def active : List ℕ := [0,5,10,15,27,30,85,90,95,170,175,255]

omit u in
set_option maxRecDepth 16384 in
private theorem coverage (a : Cell) (p : standard.support a.base) : a.base.code ∈ active := by
  have h : ∀ i j k l, standard.support (Cell.base ⟨i,j,k,l⟩) →
      (Cell.base ⟨i,j,k,l⟩).code ∈ active := by decide +kernel
  exact h a.i a.j a.k a.l p

include v
variable (h : M.C = N.C)
include h

private theorem agree (i : ℕ) (p : i ∈ active) : value M 1 i = value N 1 i := by
  simp only [active,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [u.spec.cell0,u.spec.cell5,u.spec.cell27,u.spec.cell30,u.spec.cell85,
      u.spec.cell170,u.spec.cell175,u.spec.cell255,u.cell90,u.cell95,u.first,u.second,
      v.spec.cell0,v.spec.cell5,v.spec.cell27,v.spec.cell30,v.spec.cell85,
      v.spec.cell170,v.spec.cell175,v.spec.cell255,v.cell90,v.cell95,v.first,v.second,h]

theorem cell (a : Cell) : a.val M 1 = a.val N 1 := by
  rw [u.spec.reduce,v.spec.reduce]
  split
  · next p =>
      have w := agree u v h a.base.code (coverage a p)
      rw [value,value,Cell.ofCode_code] at w
      rw [w]
  rfl

theorem recoupling (i j k l : Copy) : M.F i j k l = N.F i j k l := by
  have w := cell u v h ⟨i,j,standard.mate k,standard.mate l⟩
  dsimp only [Cell.val,Matrices.cell] at w
  have a (X : Matrices) (r : standard.Matches X 1) (x : Copy) :
      X.mate 1 (standard.mate x) = x := by rw [r.mate,Matrices.mate_mate]
  simpa only [a _ u.spec,a _ v.spec] using w

theorem eq : M = N := by
  have s := u.spec.normal
  have r := v.spec.normal
  apply s.laws.determined r.laws (u.spec.line.symm.trans v.spec.line)
  · funext a b
    cases a <;> cases b <;>
      simp only [s.laws.slide_none_left,s.laws.slide_none_right,
        r.laws.slide_none_left,r.laws.slide_none_right,s.slide_eq,r.slide_eq,
        ← u.spec.slide,← v.spec.slide,← u.spec.skew,← v.spec.skew]
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [s.laws.invalid_left,s.laws.invalid_right,s.laws.invalid_in,
      s.laws.invalid_out,s.laws.invalid_row,s.laws.invalid_column,
      r.laws.invalid_left,r.laws.invalid_right,r.laws.invalid_in,
      r.laws.invalid_out,r.laws.invalid_row,r.laws.invalid_column,
      s.column_eq,r.column_eq,s.row_eq,r.row_eq,s.rotation_eq,r.rotation_eq,
      Matrices.vacuum,Matrices.full,recoupling u v h,
      ← u.spec.mate,← v.spec.mate,← u.spec.β,← v.spec.β,
      ← u.spec.p,← v.spec.p,← u.spec.q,← v.spec.q,h]

end Standardized
end Spectrum
end CatLib.RankFour.TwoDTwo
