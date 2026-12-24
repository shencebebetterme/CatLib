/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:02:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerCoefficients

/-! # Laurent polynomial matrix coefficients for a lowest weight

Move generators across words of raising operators using the mixed
commutator. This only uses symmetric quantum integers, so the same
calculation specializes to the classical mixed commutator at one.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.WordCoefficient
open LaurentPolynomial Lusztig Module
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} (A : Matrix ι ι ℤ) (a : ι → ℤ)

def level (i : ι) : List ι → ℤ
  | [] => a i
  | j::l => A i j + level i l

variable [DecidableEq ι] {R : Type*} [CommRing R]
    (t b : ι → ℤ → R)

/-- The transpose of the lowering operator on raising words. -/
def lower (i : ι) (f : List ι → R) : List ι → R
  | [] => 0
  | j::l => lower i (fun u => f (j::u)) l -
    if i = j then b i (level A a i l) * f l else 0

def step : Generator ι → (List ι → R) → List ι → R
  | .E i, f => fun u => f (i::u)
  | .F i, f => lower A a b i f
  | .K i, f => fun u => t i (level A a i u) * f u
  | .Kinv i, f => fun u => t i (-(level A a i u)) * f u

def run (f : List ι → R) : List (Generator ι) → R
  | [] => f []
  | i::l => run (step A a t b i f) l

def vacuum : List ι → R
  | [] => 1
  | _::_ => 0

variable {S : Type*} [CommRing S] (φ : R →+* S) (t' b' : ι → ℤ → S)
    (ht : ∀ i n, φ (t i n) = t' i n) (hb : ∀ i n, φ (b i n) = b' i n)
include hb

theorem map_lower (i : ι) (f : List ι → R) (u : List ι) :
    φ (lower A a b i f u) = lower A a b' i (φ ∘ f) u := by
  induction u generalizing f with
  | nil => simp [lower]
  | cons j l ih =>
    rw [lower,lower,map_sub,ih]
    split <;> simp [hb,Function.comp_def]

include ht
theorem map_run (f : List ι → R) (w : List (Generator ι)) :
    φ (run A a t b f w) = run A a t' b' (φ ∘ f) w := by
  induction w generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [run,run,ih]
    congr 1
    funext u
    cases i <;> simp [step,ht,map_lower A a b φ b' hb]

omit ht hb [DecidableEq ι] in
theorem map_vacuum : φ ∘ vacuum (ι:=ι) = vacuum := by
  funext u
  cases u <;> simp [vacuum]

def number (d : ℕ) (n : ℤ) : Coeff :=
  gaussian d n.toNat 1 - gaussian d (-n).toNat 1

def entry (d : ι → ℕ) (w : List (Generator ι)) : Coeff :=
  run A a (fun i n => T (d i * n)) (fun i => number (d i)) vacuum w

omit ht hb [DecidableEq ι] in
theorem specialize_number {k : Type*} [Field k] (D : Datum k ι) (i : ι) (n : ℤ) :
    eval D.q (number (D.d i) n) = quantumInteger k (D.param i) n := by
  rw [number,map_sub,map_gaussian _ D.q (eval_weight _),map_gaussian _ D.q (eval_weight _)]
  change quantumChoose (D.param i) _ 1 - quantumChoose (D.param i) _ 1 = _
  rw [choose_one,choose_one]
  rcases le_total 0 n with h|h
  · rw [Int.toNat_of_nonneg h,Int.toNat_eq_zero.mpr (by omega)]
    simp [quantumInteger]
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ -n),Int.toNat_eq_zero.mpr h,quantumInteger_neg]
    simp [quantumInteger]

omit ht hb in
theorem specialize {k : Type*} [Field k] (D : Datum k ι) (w : List (Generator ι)) :
    eval D.q (entry D.A a D.d w) =
    run D.A a (fun i => weight (D.param i)) (fun i => quantumInteger k (D.param i)) vacuum w := by
  rw [entry,map_run _ _ _ _ _ _ _ (fun i n => map_local_weight _ D.q (eval_weight _) (D.d i) n)
    (specialize_number D),map_vacuum]
  rfl


omit ht hb [DecidableEq ι] in
theorem number_one {k : Type*} [Field k] (d : ℕ) (z : ℤ) :
    eval (1:kˣ) (number d z) = z := by
  have value (n : ℕ) : eval (1:kˣ) (gaussian d n 1) = n := by
    induction n with
    | zero => simp [gaussian]
    | succ n ih =>
      rw [gaussian,map_add,map_mul,map_mul,ih,eval_weight,eval_weight]
      simp [weight,gaussian]
  rw [number,map_sub,value,value]
  rw [← Int.cast_natCast,← Int.cast_natCast (n:=(-z).toNat),← Int.cast_sub,
    Int.toNat_sub_toNat_neg]

omit ht hb in
theorem classical {k : Type*} [Field k] (d : ι → ℕ) (w : List (Generator ι)) :
    eval (1:kˣ) (entry A a d w) =
    run A a (fun _ _ => (1:k)) (fun _ n => (n:k)) vacuum w := by
  rw [entry,map_run _ _ _ _ _ (fun _ _ => (1:k)) (fun _ n => (n:k))
    (fun i n => by simp [eval_weight,weight]) (fun i n => number_one _ _),map_vacuum]


end CatLib.QuantumGroup.WordCoefficient

namespace CatLib.QuantumGroup.WordCoefficient
open Module
variable {ι k V : Type*} [DecidableEq ι] [Field k] [AddCommGroup V] [Module k V]
    (A : Matrix ι ι ℤ) (a : ι → ℤ) (t b : ι → ℤ → k)
    (op : Generator ι → End k V) (v : V)

def path : List ι → V
  | [] => v
  | i::u => op (.E i) (path u)

def applyWord : List (Generator ι) → V
  | [] => v
  | i::u => op i (applyWord u)

structure Rules : Prop where
  lowest : ∀ i, op (.F i) v = 0
  mixed : ∀ i j u, op (.F i) (op (.E j) (path op v u)) =
    op (.E j) (op (.F i) (path op v u)) -
      if i = j then b i (level A a i u) • path op v u else 0
  torus : ∀ i u, op (.K i) (path op v u) = t i (level A a i u) • path op v u
  inverse : ∀ i u, op (.Kinv i) (path op v u) = t i (-(level A a i u)) • path op v u

namespace Rules
variable {A a t b op v} (h : Rules A a t b op v)
include h

theorem lowering (i : ι) (f : V →ₗ[k] k) (u : List ι) :
    f (op (.F i) (path op v u)) = lower A a b i (f ∘ path op v) u := by
  induction u generalizing f with
  | nil => rw [path,h.lowest,map_zero,lower]
  | cons j l ih =>
    rw [path,h.mixed,map_sub,lower]
    have e := ih (f.comp (op (.E j)))
    change f (op (.E j) _) = _ at e
    rw [e]
    split <;> simp [Function.comp_def,path]

theorem evaluate (f : V →ₗ[k] k) (w : List (Generator ι)) :
    f (applyWord op v w) = run A a t b (f ∘ path op v) w := by
  induction w generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [applyWord,run,← LinearMap.comp_apply,ih]
    congr 1
    funext u
    cases i <;> simp [step,path,h.torus,h.inverse,h.lowering]

theorem coefficient (f : V →ₗ[k] k) (one : f v = 1)
    (up : ∀ i y, f (op (.E i) y) = 0) (w : List (Generator ι)) :
    f (applyWord op v w) = run A a t b vacuum w := by
  rw [h.evaluate]
  congr 1
  funext l
  cases l <;> simp [path,one,up,vacuum]

end Rules

end CatLib.QuantumGroup.WordCoefficient
