/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Exchange

/-! # Path coordinates using only elementary interchanges

A tree gives a parenthesized product of generators. At each internal node
the path records the intermediate label. In order to transport a map one
right step, we move that step through an inclusion and through a projection.
The latter uses the transposed coefficients of the inverse matrix.

The labels use the reduced-word order of `Actions.word`. The signs and
path order agree with He, Liu and Palcoux, §9.
-/

@[expose] public section
namespace CatLib.MoritaClassification.RankTen.Path

open Actions
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Label := Fin 24

/-- Coefficients `a + bα` with `α = φ - 1`. -/
structure Z where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Z
def one : Z := ⟨1,0⟩
def zero : Z := ⟨0,0⟩
def add (x y : Z) : Z := ⟨x.a+y.a,x.b+y.b⟩
def mul (x y : Z) : Z := ⟨x.a*y.a+x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b⟩
end Z

/-- At a leaf `none` is the empty word and `some c` is generator `c`. -/
inductive Shape
  | leaf : Option Color → Shape
  | pair : Shape → Shape → Shape
  deriving DecidableEq, Repr

inductive Trail
  | tip
  | node (mid : Label) (outer inner : Trail)
  deriving DecidableEq, Repr

/-- Available steps, ordered moving before stationary. -/
def step (mate : Label → Label) (x : Label) : List Label :=
  let y := mate x
  if rank24.height y < rank24.height x then [y,x] else [y]

def fwd : Option Color → Label → List Label
  | none, x => [x]
  | some c, x => step (Exchange.left c) x

def rgt (r : Color) (x y : Label) : Prop := y ∈ step (rank24.mate r) x
instance (r : Color) (x y : Label) : Decidable (rgt r x y) := by unfold rgt; infer_instance

def ok : Shape → Label → Label → Trail → Bool
  | .leaf c,x,y,.tip => decide (y ∈ fwd c x)
  | .pair a b,x,y,.node m p q => ok b x m q && ok a m y p
  | _,_,_,_ => false

structure Term where
  y : Label
  p : Trail
  w : Z
  deriving Repr

/-- The two-by-two interchange, with descent rescaling. -/
def U (row col : Bool) : Z :=
  if row then (if col then ⟨0,1⟩ else Z.one)
  else (if col then ⟨0,1⟩ else ⟨0,-1⟩)

def cross (inverse : Bool) (c : Option Color) (r : Color) (x x' y' : Label) : List Term :=
  let before := (fwd c x).filter fun y => decide (rgt r y y')
  let col := (fwd c x').head? == some y'
  before.map fun y =>
    let row := (fwd c x).head? == some y
    ⟨y,.tip, if before.length = 2 then (if inverse then U col row else U row col) else Z.one⟩

/-- Move one right edge across a product of arbitrary length. -/
def slide (inv : Bool) (r : Color) : Shape → Label → Label → Label → Trail → List Term
  | .leaf c,x,x',y',.tip => cross inv c r x x' y'
  | .pair a b,x,x',y',.node m' p q =>
    (slide inv r b x x' m' q).flatMap fun u =>
      (slide inv r a u.y m' y' p).map fun v =>
        ⟨v.y,.node u.y v.p u.p, Z.mul u.w v.w⟩
  | _,_,_,_,_ => []

theorem slide_ok (inv : Bool) (r : Color) (s : Shape) (x x' y' : Label) (p : Trail)
    (u : Term) (h : u ∈ slide inv r s x x' y' p) : ok s x u.y u.p ∧ rgt r u.y y' := by
  induction s generalizing x x' y' p u with
  | leaf c =>
    cases p with
    | tip =>
      simp only [slide,cross,List.mem_map,List.mem_filter,decide_eq_true_eq] at h
      obtain ⟨y,⟨hy,hr⟩,rfl⟩ := h
      exact ⟨by simp [ok,hy],hr⟩
    | node => simp [slide] at h
  | pair a b ia ib =>
    cases p with
    | tip => simp [slide] at h
    | node m p q =>
      simp only [slide,List.mem_flatMap,List.mem_map] at h
      obtain ⟨v,hv,w,hw,rfl⟩ := h
      obtain ⟨p₁,_⟩ := ib _ _ _ _ _ hv
      obtain ⟨p₂,p₃⟩ := ia _ _ _ _ _ hw
      exact ⟨by simp only [ok,p₁,p₂,Bool.and_self],p₃⟩

/-- Right edges from the unit, latest step first. -/
abbrev Route := List (Label × Color)
def endAt : Route → Label
  | [] => 0
  | (x,_) :: _ => x

def valid : Route → Bool
  | [] => true
  | (x,r) :: p => valid p && decide (rgt r (endAt p) x)

def accum {α : Type*} (l : List α) (f : α → Z) : Z :=
  (l.map f).foldr Z.add Z.zero

/-- Coefficient of the translate of a root matrix unit. Both paths
are moved one right step at a time. Only terms with common terminal
vertex can contribute. -/
def transfer (a b : Shape) (target : Label) (input output : Trail) :
    Route → Label → Trail → Trail → Z
  | [],y,p,q => if y = target ∧ p = input ∧ q = output then Z.one else Z.zero
  | (x',r) :: route,y',p,q =>
    let x := endAt route
    accum (slide false r a x x' y' p) fun u =>
      accum (slide true r b x x' y' q) fun v =>
        if u.y = v.y then Z.mul (Z.mul u.w v.w) (transfer a b target input output route u.y u.p v.p)
        else Z.zero

def wordP := Shape.pair (.leaf (some s₂))
  (.pair (.leaf (some s₃)) (.pair (.leaf (some s₁)) (.leaf (some s₂))))
def wordQ := Shape.pair (.leaf (some s₁))
  (.pair (.leaf (some s₂)) (.pair (.leaf (some s₃))
    (.pair (.leaf (some s₂)) (.leaf (some s₁)))))

def block : Fin 3 → Shape := ![.leaf none,wordP,wordQ]
def label : Fin 3 → Label := ![0,18,21]
def root : Fin 3 → Trail :=
  ![.tip, .node 11 .tip (.node 4 .tip (.node 2 .tip .tip)),
    .node 19 .tip (.node 14 .tip (.node 6 .tip (.node 1 .tip .tip)))]
def route : Fin 3 → Route :=
  ![[],[(18,s₂),(12,s₁),(7,s₃),(2,s₂)],
    [(21,s₁),(16,s₂),(10,s₃),(4,s₂),(1,s₁)]]

theorem routes : ∀ i, valid (route i) ∧ endAt (route i) = label i ∧
    ok (block i) 0 (label i) (root i) := by decide +kernel

end CatLib.MoritaClassification.RankTen.Path
