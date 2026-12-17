/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugeTransport

/-! # A certificate for simultaneous normalization

A list of powers is checked by adding exponents at equal indices.
The same calculation works for the edge variables and the orbit
variables. The kernel checks the monomial comparisons before using
any of the integer combinations.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge

open CategoryTheory MonoidalCategory Actions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def neg (u : List Atom) : List Atom :=
  u.map fun t => (t.1,t.2.1,t.2.2.1,-t.2.2.2)

def times (n : ℤ) (u : List Atom) : List Atom :=
  u.map fun t => (t.1,t.2.1,t.2.2.1,n * t.2.2.2)

def merge (a : Atom) : List Atom → List Atom
  | [] => [a]
  | b :: l =>
    if a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 then
      (a.1,a.2.1,a.2.2.1,a.2.2.2 + b.2.2.2) :: l
    else b :: merge a l

def balanced (l : List Atom) : Bool :=
  (l.foldr merge []).all fun a => a.2.2.2 == 0

variable (h : Weights)

theorem mon_nil : mon h [] = 1 := rfl

theorem mon_cons (c r : Color) (x : Label) (n : ℤ) (l : List Atom) :
    mon h ((c,r,x,n) :: l) = h c r x ^ n * mon h l := rfl

theorem mon_neg (l : List Atom) : mon h (neg l) = (mon h l)⁻¹ := by
  induction l with
  | nil => simp [neg,mon_nil]
  | cons a l ih =>
    obtain ⟨c,r,x,n⟩ := a
    unfold neg at *
    rw [List.map_cons, mon_cons, mon_cons, ih,zpow_neg, mul_inv]

theorem mon_times (n : ℤ) (l : List Atom) : mon h (times n l) = mon h l ^ n := by
  induction l with
  | nil => simp [times,mon_nil]
  | cons a l ih =>
    obtain ⟨c,r,x,m⟩ := a
    unfold times at *
    rw [List.map_cons, mon_cons, mon_cons, ih, mul_zpow]
    simp only [mul_comm n m,zpow_mul]

private theorem mon_merge (a : Atom) (l : List Atom) : mon h (merge a l) = mon h (a :: l) := by
  obtain ⟨c,r,x,n⟩ := a
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨d,s,y,m⟩ := b
    simp only [merge]
    split
    · next eq =>
      obtain ⟨rfl,rfl,rfl⟩ := eq
      rw [mon_cons,mon_cons,mon_cons,zpow_add,mul_assoc]
    rw [mon_cons,ih,mon_cons,mon_cons,mon_cons,mul_left_comm]

private theorem fold_merge (l : List Atom) : mon h (l.foldr merge []) = mon h l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c,r,x,n⟩ := a
    rw [List.foldr_cons,mon_merge,mon_cons,mon_cons,ih]

theorem mon_balanced (l : List Atom) (p : balanced l) : mon h l = 1 := by
  rw [← fold_merge]
  unfold balanced at p
  generalize l.foldr merge [] = t at *
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨c,r,x,n⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at p
    rw [mon_cons,p.1,zpow_zero,one_mul,ih p.2]

/-- An edge variable is recorded as `(color,side,lower vertex)` with
side 0 for left and 1 for right. -/
def edge (c s : Color) (x y : Label) : List Atom :=
  if x = y then []
  else if rank24.height x < rank24.height y then [(c,s,x,1)] else [(c,s,y,-1)]

/-- The powers introduced by rescaling the four inclusion/projection
maps defining an entry of the interchange. -/
def ratio (c r : Color) (x x' y y' : Label) : List Atom :=
  edge c 0 x' y' ++ edge r 1 x x' ++ neg (edge c 0 x y) ++ neg (edge r 1 y y')

/-- At a minimal vertex the face variable transforms by this character. -/
def boundary (c r : Color) (x : Label) : List Atom :=
  [(r,1,x,1),(c,0,x,-1)] ++
    if Exchange.left c x = rank24.mate r x then []
    else [(c,0,rank24.mate r x,1),(r,1,Exchange.left c x,-1)]

private def check (c r : Color) (x : Label) : Bool :=
  (step (rank24.mate r) x).all fun x' =>
    (fwd (some c) x').all fun y' =>
      (fwd (some c) x).all fun y =>
        if rgt r y y' then balanced (ratio c r x x' y y' ++
          neg (times (exponent c r x x' y y') (boundary c r (base c r x))))
        else true

set_option maxHeartbeats 4000000 in
private theorem check_all : ∀ c r x, check c r x := by decide +kernel

theorem mon_ratio (c r : Color) (x x' y y' : Label) (a : rgt r x x')
    (b : y' ∈ fwd (some c) x') (d : y ∈ fwd (some c) x) (f : rgt r y y') :
    mon h (ratio c r x x' y y') =
      mon h (boundary c r (base c r x)) ^ exponent c r x x' y y' := by
  have p := check_all c r x
  simp only [check,List.all_eq_true] at p
  have u := p _ a _ b _ d
  rw [ite_eq_left f] at u
  have q := mon_balanced h _ u
  rw [mon_append,mon_neg,mon_times,mul_inv_eq_one] at q
  exact q

structure Test where
  d : Comparison
  lhs : List Atom
  rhs : List Atom

def Test.valid (t : Test) : Prop :=
  t.d.ready ∧ t.d.along t.d.left = [(Z.one,t.lhs)] ∧ t.d.along t.d.right = [(Z.one,t.rhs)]

instance (t : Test) : Decidable t.valid := by unfold Test.valid; infer_instance

abbrev Tests := Fin 14 → Test

def combine (tests : Tests) (l : List (Fin 14 × ℤ)) : List Atom :=
  l.flatMap fun (i,n) => times n ((tests i).lhs ++ neg (tests i).rhs)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {M : Model C}
    {h : Weights} (E : Weighted M h)

include E in
theorem mon_combine (tests : Tests) (v : ∀ i, (tests i).valid) (l : List (Fin 14 × ℤ)) :
    mon h (combine tests l) = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨j,n⟩ := i
    have p := v j
    have e := mon_compare E _ p.1 _ _ p.2.1 p.2.2
    unfold combine at *
    rw [List.flatMap_cons, mon_append, ih]
    simp only [mon_times,mon_append,mon_neg,e,mul_inv_cancel,one_zpow,mul_one]

abbrev Substitution := Color → Color → Label → List Atom
abbrev Witness := Color → Color → Label → List (Fin 14 × ℤ)

def plug (g : Substitution) (l : List Atom) : List Atom :=
  l.flatMap fun (c,r,x,n) => times n (g c r x)

def rescaling (h : Weights) (g : Substitution) : Weights :=
  fun c r x => mon h (g c r x)

theorem mon_plug (g : Substitution) (l : List Atom) :
    mon h (plug g l) = mon (rescaling h g) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c,r,x,n⟩ := p
    unfold plug at *
    rw [List.flatMap_cons,mon_append,ih,mon_cons]
    simp only [mon_times,rescaling]

/-- An integral combination of comparisons certifies that a specific
choice of edge variables cancels the parameter on this orbit. -/
def certified (tests : Tests) (g : Substitution) (w : Witness) (c r : Color) (x : Label) : Bool :=
  if base c r x = x then
    balanced ((c,r,x,1) :: (plug g (boundary c r x) ++ neg (combine tests (w c r x))))
  else true

private theorem idempotent : ∀ c r x, base c r (base c r x) = base c r x := by decide +kernel

include E in
theorem of_certificate (tests : Tests) (v : ∀ i, (tests i).valid)
    (g : Substitution) (w : Witness) (p : ∀ c r x, certified tests g w c r x)
    (c r : Color) (x : Label) :
    h c r (base c r x) * mon (rescaling h g) (boundary c r (base c r x)) = 1 := by
  have eq := p c r (base c r x)
  rw [certified,ite_eq_left (idempotent c r x)] at eq
  have q := mon_balanced h _ eq
  rw [mon_cons, zpow_one, mon_append, mon_plug, mon_neg, mon_combine E tests v,
    inv_one, mul_one] at q
  exact q

end CatLib.MoritaClassification.RankTen.Path.Gauge
