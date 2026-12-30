/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:50:34 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Contractions
public import CatLib.Classification.RankFour.TwoDTwo.Tetrahedron

/-! # The seven contractions as consequences of the four-generator relation -/


@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


def channels (M : Matrices) (t : ℂ) : Channels ℂ where
  mate := M.mate t
  C := M.C
  p := M.p t
  q := M.q t
  β := M.β
  e := M.e
  w := M.w
  act := M.act
  F := M.F

theorem channel_sum (f : Copy → ℂ) : Channels.sum f = ∑ i, f i := by
  rw [Fintype.sum_prod_type,Channels.sum]
  simp only [Fintype.sum_bool,add_comm,add_assoc]

namespace Normal

theorem contract (s : M.Normal t) (u : Contraction) :
    ((M.channels t).contract u).1 = ((M.channels t).contract u).2 := by
  cases u
  case' cup i j =>
    have h := s.laws.reduceSquare none none none (some i) (some j) none
  case' cap i j =>
    have h := s.laws.reduceSquare (some i) (some j) none none none none
  case' trace i j =>
    have h := s.laws.reduceSquare none none (some i) none none (some j)
  case' left i j k l =>
    have h := s.laws.reduceSquare (some i) (some j) (some k) none none (some l)
  case' right i j k l =>
    have h := s.laws.reduceSquare none none (some i) (some j) (some k) (some l)
  case' middle i j l r =>
    have h := s.laws.reduceSquare (some i) (some j) none (some l) (some r) none
  case' pentagon i j k l r q =>
    have h := s.laws.reduceSquare (some i) (some j) (some k) (some l) (some r) (some q)
  all_goals
    expand_slots s at h
    simp only [Channels.contract,channel_sum,channels]
    exact h

end Normal
end CatLib.RankFour.TwoDTwo.Matrices
