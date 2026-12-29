/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:55:01 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Dimensions

/-! # Solving the dimension equations one row at a time

Write `t i j k = N(i,j;k*)`. In a commutative fusion ring this tensor is
symmetric in all three positions. The dimension equation for the product
of the i-th and j-th simples, for i ≤ j, therefore has only the unknowns
`t i j k` with k ≥ j once the preceding rows have been determined.
-/

@[expose] public section
namespace CatLib.RankFive.Integral

/-- The duality on the four nonunit labels. -/
structure Flip where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  deriving DecidableEq, Repr

def Flip.atLabel (u : Flip) : Fin 5 → Fin 5 := ![0,u.a,u.b,u.c,u.d]

def flips : List Flip :=
  [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨3,2,1,4⟩, ⟨4,2,3,1⟩, ⟨1,3,2,4⟩,
   ⟨1,4,3,2⟩, ⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨3,4,1,2⟩, ⟨4,3,2,1⟩]

theorem mem_flips (u : Flip) (inv : ∀ i, u.atLabel (u.atLabel i) = i) : u ∈ flips := by
  have h : ∀ a b c d : Fin 5, let v := Flip.mk a b c d
      (∀ i, v.atLabel (v.atLabel i) = i) → v ∈ flips := by decide +kernel
  exact h _ _ _ _ inv

namespace Rows

def one (d t r : ℕ) : List ℕ :=
  if r ≤ t ∧ d ∣ t - r then [(t-r)/d] else []

def add {α : Type} (a t r : ℕ) (next : ℕ → List α) : List (ℕ × α) :=
  (List.range ((t-r)/a+1)).flatMap fun x => (next (r+a*x)).map (x, ·)

def two (c d t r : ℕ) := add c t r (one d t)
def three (b c d t r : ℕ) := add b t r (two c d t)
def four (a b c d t r : ℕ) := add a t r (three b c d t)

private theorem mem_one {d t r x : ℕ} (hd : 0 < d) (h : t = r+d*x) :
    x ∈ one d t r := by
  subst t
  simp [one,Nat.mul_div_cancel_left _ hd]

private theorem mem_add {α : Type} {a t r x : ℕ} {next : ℕ → List α} {y : α}
    (ha : 0 < a) (h : r+a*x ≤ t) (hy : y ∈ next (r+a*x)) : (x,y) ∈ add a t r next := by
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_range.mpr (Nat.lt_succ_of_le ?_),List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  rw [Nat.le_div_iff_mul_le ha, mul_comm]
  omega

private theorem mem_two {c d t r x y : ℕ} (hc : 0 < c) (hd : 0 < d)
    (h : t = r+c*x+d*y) : (x,y) ∈ two c d t r :=
  mem_add hc (by omega) (mem_one hd h)

private theorem mem_three {b c d t r x y z : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : t = r+b*x+c*y+d*z) : (x,y,z) ∈ three b c d t r :=
  mem_add hb (by omega) (mem_two hc hd h)

private theorem mem_four {a b c d t r x y z w : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : t = r+a*x+b*y+c*z+d*w) :
    (x,y,z,w) ∈ four a b c d t r :=
  mem_add ha (by omega) (mem_three hb hc hd h)

end Rows

open Rows

/-- Independent entries of the symmetric tensor on the nonunit labels. -/
structure Cube where
  t111 : ℕ
  t112 : ℕ
  t113 : ℕ
  t114 : ℕ
  t122 : ℕ
  t123 : ℕ
  t124 : ℕ
  t133 : ℕ
  t134 : ℕ
  t144 : ℕ
  t222 : ℕ
  t223 : ℕ
  t224 : ℕ
  t233 : ℕ
  t234 : ℕ
  t244 : ℕ
  t333 : ℕ
  t334 : ℕ
  t344 : ℕ
  t444 : ℕ
  deriving DecidableEq, Repr

def Flip.unit (u : Flip) (i j : Fin 5) : ℕ := if u.atLabel i = j then 1 else 0

/-- The ten equations, indexed by the ordered pairs of nonunit labels. -/
def Fits (p : Profile) (u : Flip) (x : Cube) : Prop :=
  p.a*p.a = u.unit 1 1 + p.a*x.t111 + p.b*x.t112 + p.c*x.t113 + p.d*x.t114 ∧
  p.a*p.b = u.unit 1 2 + p.a*x.t112 + p.b*x.t122 + p.c*x.t123 + p.d*x.t124 ∧
  p.a*p.c = u.unit 1 3 + p.a*x.t113 + p.b*x.t123 + p.c*x.t133 + p.d*x.t134 ∧
  p.a*p.d = u.unit 1 4 + p.a*x.t114 + p.b*x.t124 + p.c*x.t134 + p.d*x.t144 ∧
  p.b*p.b = u.unit 2 2 + p.a*x.t122 + p.b*x.t222 + p.c*x.t223 + p.d*x.t224 ∧
  p.b*p.c = u.unit 2 3 + p.a*x.t123 + p.b*x.t223 + p.c*x.t233 + p.d*x.t234 ∧
  p.b*p.d = u.unit 2 4 + p.a*x.t124 + p.b*x.t224 + p.c*x.t234 + p.d*x.t244 ∧
  p.c*p.c = u.unit 3 3 + p.a*x.t133 + p.b*x.t233 + p.c*x.t333 + p.d*x.t334 ∧
  p.c*p.d = u.unit 3 4 + p.a*x.t134 + p.b*x.t234 + p.c*x.t334 + p.d*x.t344 ∧
  p.d*p.d = u.unit 4 4 + p.a*x.t144 + p.b*x.t244 + p.c*x.t344 + p.d*x.t444

/-- Branch only over the as yet undetermined entries. -/
def solve (p : Profile) (u : Flip) : List Cube :=
  (four p.a p.b p.c p.d (p.a*p.a) (u.unit 1 1)).flatMap fun (t111,t112,t113,t114) =>
  (three p.b p.c p.d (p.a*p.b) (u.unit 1 2 + p.a*t112)).flatMap fun (t122,t123,t124) =>
  (two p.c p.d (p.a*p.c) (u.unit 1 3 + p.a*t113 + p.b*t123)).flatMap fun (t133,t134) =>
  (one p.d (p.a*p.d) (u.unit 1 4 + p.a*t114 + p.b*t124 + p.c*t134)).flatMap fun t144 =>
  (three p.b p.c p.d (p.b*p.b) (u.unit 2 2 + p.a*t122)).flatMap fun (t222,t223,t224) =>
  (two p.c p.d (p.b*p.c) (u.unit 2 3 + p.a*t123 + p.b*t223)).flatMap fun (t233,t234) =>
  (one p.d (p.b*p.d) (u.unit 2 4 + p.a*t124 + p.b*t224 + p.c*t234)).flatMap fun t244 =>
  (two p.c p.d (p.c*p.c) (u.unit 3 3 + p.a*t133 + p.b*t233)).flatMap fun (t333,t334) =>
  (one p.d (p.c*p.d) (u.unit 3 4 + p.a*t134 + p.b*t234 + p.c*t334)).flatMap fun t344 =>
  (one p.d (p.d*p.d) (u.unit 4 4 + p.a*t144 + p.b*t244 + p.c*t344)).map fun t444 =>
  ⟨t111,t112,t113,t114,t122,t123,t124,t133,t134,t144,
   t222,t223,t224,t233,t234,t244,t333,t334,t344,t444⟩

theorem mem_solve {p : Profile} {u : Flip} {x : Cube}
    (ha : 0 < p.a) (hb : 0 < p.b) (hc : 0 < p.c) (hd : 0 < p.d)
    (h : Fits p u x) : x ∈ solve p u := by
  unfold solve
  obtain ⟨h11,h12,h13,h14,h22,h23,h24,h33,h34,h44⟩ := h
  refine List.mem_flatMap.mpr ⟨(x.t111,x.t112,x.t113,x.t114),mem_four ha hb hc hd h11,?_⟩
  refine List.mem_flatMap.mpr ⟨(x.t122,x.t123,x.t124),mem_three hb hc hd h12,?_⟩
  refine List.mem_flatMap.mpr ⟨(x.t133,x.t134),mem_two hc hd h13,?_⟩
  refine List.mem_flatMap.mpr ⟨x.t144,mem_one hd h14,?_⟩
  refine List.mem_flatMap.mpr ⟨(x.t222,x.t223,x.t224),mem_three hb hc hd h22,?_⟩
  refine List.mem_flatMap.mpr ⟨(x.t233,x.t234),mem_two hc hd h23,?_⟩
  refine List.mem_flatMap.mpr ⟨x.t244,mem_one hd h24,?_⟩
  refine List.mem_flatMap.mpr ⟨(x.t333,x.t334),mem_two hc hd h33,?_⟩
  refine List.mem_flatMap.mpr ⟨x.t344,mem_one hd h34,?_⟩
  exact List.mem_map.mpr ⟨x.t444,mem_one hd h44,rfl⟩

end CatLib.RankFive.Integral
