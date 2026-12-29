/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:37:57 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.MomentObstruction
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Three distinct rational codegrees in the quadratic case

When the three codegrees are distinct, each of the complementary rows
is rational and thus integer valued. The moment equation bounds every
column by a linear inequality in the three squared entries. Adding the
four inequalities contradicts the three known row norms. The list of
possible spectra comes from the projection estimate in §12.2 of S.
Palcoux, *Grothendieck rings of complex fusion categories: rank 5*.
-/

@[expose] public section
namespace CatLib.RankFive.Quadratic
set_option maxRecDepth 5000

/-- The three complementary codegrees and the field discriminant. -/
structure Spectrum where
  f : ℕ
  g : ℕ
  h : ℕ
  c : ℕ
  deriving DecidableEq

/-- Moments cleared by the product of the three codegrees. -/
def Spectrum.column (s : Spectrum) (x y z : ℤ) : Moments :=
  let f : ℤ := s.f
  let g : ℤ := s.g
  let h : ℤ := s.h
  ⟨f*g*h, f*g*h-g*h-f*h-f*g,
    -(x*g*h+y*f*h+z*f*g), f*g*h-(x^2*g*h+y^2*f*h+z^2*f*g), x^3*g*h+y^3*f*h+z^3*f*g⟩

structure Bound where
  a : ℤ
  b : ℤ
  d : ℤ
  k : ℤ
  mods : List ℕ

namespace Bound

def tests (r : ℕ) : List ℤ :=
  (List.range (2*r+1)).map fun j : ℕ => (j : ℤ)-r

theorem mem_tests {r : ℕ} {i : ℤ} (h : -(r : ℤ) ≤ i) (h' : i ≤ r) : i ∈ tests r := by
  rw [tests,List.mem_map]
  refine ⟨(i+r).toNat,?_,?_⟩
  · rw [List.mem_range]
    omega
  · omega

def eval (w : Bound) (x y z : ℤ) : ℤ := w.a*x^2 + w.b*y^2 + w.d*z^2

def valid (s : Spectrum) (w : Bound) : Bool :=
  decide (4*w.k < w.a*(s.f-1 : ℤ)+w.b*(s.g-1 : ℤ)+w.d*(s.h-1 : ℤ) ∧
    s.f ≤ 4 ∧ s.g ≤ 6 ∧ s.h ≤ 12) &&
  (tests 1).all fun x => (tests 2).all fun y => (tests 3).all fun z =>
    decide (s.f ≤ x^2 ∨ s.g ≤ y^2 ∨ s.h ≤ z^2 ∨ w.eval x y z ≤ w.k) ||
      (s.column x y z).rejects s.c w.mods

variable {s : Spectrum} {w : Bound}

theorem column_le (e : valid s w = true) {x y z : ℤ} (hx : x^2 < s.f)
    (hy : y^2 < s.g) (hz : z^2 < s.h) (m : (s.column x y z).Admits s.c) :
    w.eval x y z ≤ w.k := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨_,hf,hg,hh⟩,cert⟩ := e
  have bx : x ∈ tests 1 := by
    apply mem_tests <;> norm_num <;> by_contra! h <;> nlinarith [show (s.f : ℤ) ≤ 4 by omega]
  have byy : y ∈ tests 2 := by
    apply mem_tests <;> norm_num <;> by_contra! h <;> nlinarith [show (s.g : ℤ) ≤ 6 by omega]
  have bz : z ∈ tests 3 := by
    apply mem_tests <;> norm_num <;> by_contra! h <;> nlinarith [show (s.h : ℤ) ≤ 12 by omega]
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert x bx) y byy) z bz
  rw [Bool.or_eq_true,decide_eq_true_eq] at q
  exact (((q.resolve_right (m.permits _)).resolve_left hx.not_ge).resolve_left hy.not_ge).resolve_left
    hz.not_ge

end Bound

def distinctProof : List (Spectrum × Bound) :=
  [(⟨3,4,5,12⟩,⟨1,1,1,2,[25]⟩), (⟨3,4,5,13⟩,⟨1,1,1,2,[25]⟩),
   (⟨3,4,5,17⟩,⟨0,0,0,-1,[9,17]⟩), (⟨3,4,5,21⟩,⟨1,1,1,2,[7]⟩),
   (⟨3,4,6,12⟩,⟨0,0,0,-1,[2,3]⟩), (⟨3,4,6,13⟩,⟨0,-1,1,0,[8]⟩),
   (⟨3,4,6,17⟩,⟨1,1,0,1,[3]⟩),
   (⟨3,4,7,12⟩,⟨0,0,0,-1,[9,49]⟩), (⟨3,4,7,13⟩,⟨0,0,0,-1,[13,49]⟩),
   (⟨3,4,8,12⟩,⟨-1,4,1,4,[2,9]⟩), (⟨3,4,12,12⟩,⟨0,2,1,4,[2]⟩),
   (⟨4,5,6,5⟩,⟨0,0,1,1,[8,9]⟩), (⟨4,5,7,5⟩,⟨0,0,0,-1,[3,25,49]⟩),
   (⟨4,5,8,5⟩,⟨0,0,1,1,[8,25,64]⟩), (⟨4,5,9,5⟩,⟨3,3,1,7,[25]⟩),
   (⟨4,5,10,5⟩,⟨3,5,1,9,[5]⟩), (⟨4,6,7,5⟩,⟨0,1,0,1,[5,8,9]⟩)]

set_option maxHeartbeats 5000000 in
private theorem verified : distinctProof.all (fun p => Bound.valid p.1 p.2) = true := by
  decide +kernel

def distinctCases := distinctProof.map Prod.fst

set_option maxHeartbeats 3000000 in
theorem distinct_impossible {ι : Type*} [Fintype ι] (size : Fintype.card ι = 4)
    {s : Spectrum} (spec : s ∈ distinctCases) (x y z : ι → ℤ)
    (hx : ∑ i, (x i)^2 = (s.f : ℤ)-1)
    (hy : ∑ i, (y i)^2 = (s.g : ℤ)-1)
    (hz : ∑ i, (z i)^2 = (s.h : ℤ)-1)
    (hm : ∀ i, (s.column (x i) (y i) (z i)).Admits s.c) : False := by
  unfold distinctCases at spec
  rw [List.mem_map] at spec
  obtain ⟨⟨s,w⟩,hw,rfl⟩ := spec
  have e : Bound.valid s w = true := List.all_eq_true.mp verified (s,w) hw
  have small (u : ι → ℤ) {n : ℕ} (a : ∑ i, (u i)^2 = (n : ℤ)-1) (i : ι) :
      (u i)^2 < n := by
    have b : (u i)^2 ≤ ∑ j, (u j)^2 :=
      Finset.single_le_sum (f := fun j => (u j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    omega
  have col (i : ι) := Bound.column_le e (small x hx i) (small y hy i) (small z hz i) (hm i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => col i)
  simp only [Bound.eval,Finset.sum_add_distrib,←Finset.mul_sum,hx,hy,hz,Finset.sum_const,
    Finset.card_univ,size,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [Bound.valid,Bool.and_eq_true,decide_eq_true_eq] at e
  exact e.1.1.not_ge h

end CatLib.RankFive.Quadratic
