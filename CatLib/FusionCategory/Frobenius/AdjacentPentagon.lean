/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:07:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelSubstitution

/-! # The pentagon on consecutive cuts in the interval convention -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Double
open Disk.Intervals Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G : Type} [Group G] {s : ℕ → G} {N i j k l : ℕ}

theorem triangle {a b : G} (u : a*b*a = b*a*b) :
    b^2 * (a*b^2*a) = (a*b^2*a)*b^2 ∧ b^2 * (a*b^2*a) = (b*a^2*b)*a^2 := by
  have right {x y : G} (h : x*y*x = y*x*y) :
      (x*y^2*x)*y^2 = x*y*x*(y*x*y) := by
    calc
      _ = x*y*(y*x*y)*y := by simp only [sq,mul_assoc]
      _ = _ := by
        conv_lhs => rw [← h]
        simp only [mul_assoc]
  have e : b^2 * (a*b^2*a) = a*b*a*(b*a*b) := by
    calc
      _ = b*(b*a*b)*b*a := by simp only [sq,mul_assoc]
      _ = b*a*b*(a*b*a) := by
        conv_lhs => rw [← u]
        simp only [mul_assoc]
      _ = _ := by rw [u]
  exact ⟨e.trans (right u).symm,by rw [right u.symm,e,u]⟩

theorem pair_arc (s : ℕ → G) (i : ℕ) : arc s i (i+2) = s i ^ 2 := by
  rw [arc,Nat.add_sub_cancel_left,twist_two]

theorem triple_arc (s : ℕ → G) (i : ℕ) :
    arc s i (i+3) = s (i+1)^2 * (s i * s (i+1)^2 * s i) := by
  simp only [arc,Nat.add_sub_cancel_left,twist,wind,mul_one,one_mul,sq]


variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] {f : FreePair}

/-- With the rightmost strand numbered zero, the first letter of
the profinite word corresponds to the interval of higher indices. -/
def Five (s : ℕ → G) (f : FreePair) (a b c d e : ℕ) : Prop :=
  evaluate (arc s c e) (arc s a d) f * evaluate (arc s b e) (arc s a c) f =
    evaluate (arc s b d) (arc s a c) f * evaluate (arc s b e) (arc s a d) f *
      evaluate (arc s c e) (arc s b d) f

theorem adjacent (w : PentagonWord f) (h : Artin s N) (e : i+4 ≤ N) :
    Five s f i (i+1) (i+2) (i+3) (i+4) := by
  have u := h.near i (by omega)
  have v := h.near (i+1) (by omega)
  have d := h.far i (i+2) (by omega) (by omega)
  have x := (d.pow_left 2).pow_right 2
  obtain ⟨r,t⟩ := triangle u
  obtain ⟨q,p⟩ := triangle v
  have a := (triangle u.symm).2
  let A := s i
  let B := s (i+1)
  let C := s (i+2)
  have ab : Commute (A^2) (B*A^2*B) := a.trans (r.symm.trans t)
  have bc : Commute (B^2) (C*B^2*C) := (triangle v.symm).1
  have cb : Commute (C^2) (B*C^2*B) := q
  have ba : Commute (B^2) (A*B^2*A) := r
  have b : B^2 * (A*B^2*A) = (B*A^2*B)*A^2 := t
  have c : C^2 * (B*C^2*B) = (C*B^2*C)*B^2 := p
  unfold Five
  rw [pair_arc s (i+2),triple_arc s i,triple_arc s (i+1),pair_arc s i,pair_arc s (i+1)]
  change evaluate (C^2) (B^2 * (A*B^2*A)) f * evaluate (C^2 * (B*C^2*B)) (A^2) f =
    evaluate (B^2) (A^2) f * evaluate (C^2 * (B*C^2*B)) (B^2 * (A*B^2*A)) f *
      evaluate (C^2) (B^2) f
  conv_lhs => rw [b,cb.eq,w.drop_second x ab,w.drop_first cb x.symm]
  conv_rhs => rw [c,ba.eq,w.drop bc ba bc ba (Commute.refl _)]
  exact w.five G C B A v.symm u.symm d.symm.eq

end CatLib.Frobenius.Growth.Double
