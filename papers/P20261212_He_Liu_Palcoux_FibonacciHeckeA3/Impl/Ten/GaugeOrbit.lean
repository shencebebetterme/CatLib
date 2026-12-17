/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugeEdges
public import CatLib.FusionCategory.Fibonacci.Square

/-! # Decomposition of elementary entries into square and digon orbits

An increasing edge and a fixed Fibonacci trivalent determine all three
arrows on a string. We assemble them once for each color and check the
incidence of each elementary matrix entry in the joint orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge.Orbit

open CategoryTheory MonoidalCategory Actions Fibonacci
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev Asc (f : Label → Label) (x y : Label) : Prop :=
  f x = y ∧ f y = x ∧ rank24.height x < rank24.height y

/-- Each valid step belongs to one string. -/
def classify (f : Label → Label) (x : Label) : Bool :=
  (step f x).all fun y => decide (Asc f x y ∨ Asc f y x ∨ (y = x ∧ Asc f (f x) x))

theorem left_all : ∀ c x, classify (Exchange.left c) x := by decide +kernel
theorem right_all : ∀ r x, classify (rank24.mate r) x := by decide +kernel

variable {C : Type*} [Category* C]
    {W V : Label → C} {f : Label → Label}

/-- Three edge splittings from each string of the action. -/
structure Strings (V W : Label → C) (f : Label → Label) where
  up : ∀ x y, Asc f x y → Fibonacci.Edge (W x) (V y)
  down : ∀ x y, Asc f x y → Fibonacci.Edge (W y) (V x)
  loop : ∀ x y, Asc f x y → Fibonacci.Edge (W y) (V y)
  cover : ∀ x, classify f x

namespace Strings
variable (s : Strings V W f)

def pick (x y : Label) (h : y ∈ step f x) : Fibonacci.Edge (W x) (V y) := by
  by_cases a : Asc f x y
  · exact s.up x y a
  by_cases b : Asc f y x
  · exact s.down y x b
  have q := s.cover x
  simp only [classify,List.all_eq_true,decide_eq_true_eq] at q
  obtain ⟨rfl,t⟩ := ((q y h).resolve_left a).resolve_left b
  exact s.loop (f y) y t

theorem pick_up (x y : Label) (a : Asc f x y) (h : y ∈ step f x) :
    s.pick x y h = s.up x y a := by
  unfold pick
  rw [dite_eq_left a]

theorem pick_down (x y : Label) (a : Asc f x y) (h : x ∈ step f y) :
    s.pick y x h = s.down x y a := by
  have n : ¬ Asc f y x := fun t => lt_asymm a.2.2 t.2.2
  unfold pick
  rw [dite_eq_right n,dite_eq_left a]

theorem pick_loop (x y : Label) (a : Asc f x y) (h : y ∈ step f y) :
    s.pick y y h = s.loop x y a := by
  have n : ¬ Asc f y y := fun t => lt_irrefl _ t.2.2
  unfold pick
  rw [dite_eq_right n,dite_eq_right n]
  have q := a.2.1
  subst x
  rfl

end Strings

/-- The ordered quadruple of vertices and the two standard coefficients
with the signed exponent of the inclusion entry. -/
abbrev Info := Label × Label × Label × Label × ℤ × Z × Z

def describe (c r : Color) (x x' y y' : Label) : Info :=
  (x,x',y,y',exponent c r x x' y y',fixed false c r x x' y y',fixed true c r x x' y y')

def four (m n p q : Label) : List Info :=
  [(m,p,n,q,1,Z.one,Z.one),
   (n,q,m,p,-1,Z.one,Z.one),
   (n,q,n,q,0,Z.one,Z.one),
   (p,m,q,n,-1,Z.one,Z.one),
   (p,p,q,q,0,Z.one,Z.one),
   (q,n,p,m,1,Z.one,Z.one),
   (q,n,q,n,0,Z.one,Z.one),
   (q,q,p,p,0,Z.one,Z.one),
   (q,q,q,q,0,Z.one,Z.one)]

def two (m n : Label) : List Info :=
  [(m,n,n,m,2,Z.one,Z.one),
   (m,n,n,n,1,Z.one,Z.one),
   (n,n,n,m,1,Z.one,Z.one),
   (n,m,m,n,-2,⟨0,1⟩,⟨0,1⟩),
   (n,n,m,n,-1,Z.one,⟨0,1⟩),
   (n,m,n,n,-1,⟨0,1⟩,Z.one),
   (n,n,n,n,0,⟨0,-1⟩,⟨0,-1⟩)]

def orbit (c r : Color) (m : Label) : List Info :=
  let n := Exchange.left c m
  let p := rank24.mate r m
  if n = p then two m n else four m n p (Exchange.left c p)

private def occupied (c r : Color) (x : Label) : Bool :=
  (step (rank24.mate r) x).all fun x' =>
    (fwd (some c) x').all fun y' =>
      (fwd (some c) x).all fun y =>
        if rgt r y y' then decide (describe c r x x' y y' ∈ orbit c r (base c r x))
        else true

private theorem occupied_all : ∀ c r x, occupied c r x := by decide +kernel

theorem mem (c r : Color) (x x' y y' : Label) (a : rgt r x x')
    (b : y' ∈ fwd (some c) x') (d : y ∈ fwd (some c) x) (e : rgt r y y') :
    describe c r x x' y y' ∈ orbit c r (base c r x) := by
  have t := occupied_all c r x
  simp only [occupied,List.all_eq_true] at t
  simpa [e] using t _ a _ b _ d

theorem corners : ∀ c r m, base c r m = m →
    let n := Exchange.left c m
    let p := rank24.mate r m
    let q := Exchange.left c p
    Asc (Exchange.left c) m n ∧ Asc (rank24.mate r) m p ∧
      (n = p ∨ (Asc (Exchange.left c) p q ∧ Asc (rank24.mate r) n q)) :=
  by decide +kernel

theorem stable : ∀ c r x, base c r (base c r x) = base c r x := by decide +kernel

end CatLib.MoritaClassification.RankTen.Path.Gauge.Orbit
