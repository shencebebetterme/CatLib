/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:18:44 +08:00
-/
import integrations.gln.WordPentagon
import integrations.gln.ColoredAction
import CatLib.FusionCategory.Frobenius.OrderedIntervals
import Lean.Util.CollectAxioms

/-! # The Teichmüller formula at an adjacent pair in an interval -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

variable {m : ProfiniteInt₃} {f : F2}

open Disk.Intervals
variable {a i j k : ℕ} {P : Type} [Group P] {s : ℕ → P}

def letters (s : ℕ → P) (n a i : ℕ) := s (n-(a+i+2))

theorem relations (h : Artin s n) (a : ℕ) :
    SatisfiesBraidRelations (n-a-1) (letters s n a) := by
  constructor
  · intro k e
    have v := (h.near (n-(a+k+1+2)) (by omega)).symm
    rw [show n-(a+k+1+2)+1 = n-(a+k+2) by omega] at v
    exact v
  intro k l e v
  exact (h.far (n-(a+l+2)) (n-(a+k+2)) (by omega) (by omega)).symm

theorem winding (s : ℕ → P) (e : a+k < n) :
    yy (letters s n a) k = wind s (n-(a+k+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [yy,wind,ih (by omega),show n-(a+(k+1)+1)+1 = n-(a+k+1) by omega]
    rfl

theorem disk (h : Artin s n) (e : a+k ≤ n) :
    om (letters s n a) k = (fromRight h).t a (a+k) := by
  change _ = twist s (n-(a+k)) (n-a-(n-(a+k)))
  rw [show n-a-(n-(a+k)) = k by omega]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [om,twist,ih (by omega),winding _ (by omega),show n-(a+(k+1))+1 = n-(a+k) by omega]
    rfl


variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] [T2Space P]

theorem turn_eq (h : Artin s n) (w : PentagonWord f) (e : a+k+2 ≤ n) :
    split (fromRight h) f a (a+k) (a+k+2) =
      ev (yy (letters s n a) k) (letters s n a k ^ 2) f := by
  let T := fromRight h
  have u : T.t a (a+k+1) = T.t a (a+k) * yy (letters s n a) k := by
    have q := disk h (a := a) (k := k+1) (by omega)
    rw [om,disk h (by omega)] at q
    exact q.symm
  have d : T.t (a+k) (a+k+2) = letters s n a k ^ 2 := by
    change twist s (n-(a+k+2)) (n-(a+k)-(n-(a+k+2))) = _
    rw [show n-(a+k)-(n-(a+k+2)) = 2 by omega,twist_two]; rfl
  have c : Commute (T.t a (a+k)) (yy (letters s n a) k) := by
    have q := (T.nested (a := a) (i := a) (j := a+k) (b := a+k+1)
      le_rfl (by omega) (by omega) (by omega)).symm
    rw [u] at q
    exact mul_left_cancel (a := T.t a (a+k)) (by simpa only [mul_assoc] using q.eq)
  have b := T.apart (a := a) (b := a+k) (i := a+k) (j := a+k+2) (by omega)
    le_rfl (by omega) e
  rw [d] at b
  rw [split_pair,Association.rotation,u,d,c.eq,w.drop_first c b,Tripod.ev_eq]

omit [T2Space P] in
theorem local_letter (h : Artin s n) (e : i+2 ≤ n) (m : ProfiniteInt₃) :
    Local (fromRight h) (lp (s (n-(i+2))) m) i (i+2) := by
  intro k l kl ln v
  have c : Commute (s (n-(i+2))) (twist s (n-l) (n-k-(n-l))) := by
    rcases v with v | ⟨u,v⟩
    · exact restrict_twist h _ _ (by omega) _ fun j _ _ => h.far _ _ (by omega) (by omega)
    exact (twist_local h _ _ _ (by omega) (by omega) (by omega)).symm
  have d := (commute_profinitePow_right c.symm m).symm
  exact (d.mul_left d).mul_left c

end CatLib.Frobenius.Gln.Bands
