/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Tensor

/-! # Verification of a block of the flat transport equations -/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open AlgebraX5 AlgebraX5.Quad
set_option maxHeartbeats 1200000

variable {a b c n : ℕ}

def horner (r : ℕ) : (n : ℕ) → (Fin n → Quad) → Quad
  | 0, _ => scalar 0
  | n+1, f => (f 0).add (scale r (horner r n fun i => f i.succ))

theorem val_horner (r : ℕ) (n : ℕ) (f : Fin n → Quad) :
    (horner r n f).val = ∑ i, (r : ℂ) ^ i.val * (f i).val := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,val_add,val_scale,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

namespace Block

def plus (x y : Block a b c) : Block a b c :=
  ⟨fun i j k => (x.t i j k).add (y.t i j k), x.limit + y.limit,
    fun i j k => (x.bound i j k).add (y.bound i j k)⟩

def times (m : ℕ) (x : Block a b c) : Block a b c :=
  ⟨fun i j k => scale m (x.t i j k), m*x.limit, fun i j k => (x.bound i j k).scale m⟩

def zero : Block a b c :=
  ⟨fun _ _ _ => scalar 0, 0, by intro _ _ _ i; fin_cases i <;> decide⟩

def encode (r : ℕ) (x : Block a b c) : Quad :=
  horner (r ^ (a*b)) c fun k => horner (r ^ a) b fun j => horner r a fun i => x.t i j k

theorem val_encode (r : ℕ) (x : Block a b c) : (x.encode r).val = (pack r x.t).val := by
  simp only [encode,val_horner,pack,val_total,val_scale,Nat.cast_pow,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [pow_add,pow_mul]
  ring

theorem val_plus (r : ℕ) (x y : Block a b c) :
    ((x.plus y).encode r).val = (x.encode r).val + (y.encode r).val := by
  simp only [encode,val_horner,plus,val_add,mul_add,Finset.sum_add_distrib]

theorem val_times (r m : ℕ) (x : Block a b c) :
    ((x.times m).encode r).val = (m : ℂ) * (x.encode r).val := by
  simp only [encode,val_horner,times,val_scale,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

end Block

structure Term (a b c : ℕ) where
  n : ℕ
  m : ℕ
  l : ℕ
  D : Legs a b c n m l
  source : Block n m l

def act : List (Term a b c) → Block a b c
  | [] => Block.zero
  | t :: ts => (t.D.act t.source).plus (act ts)

def eval (r : ℕ) : List (Term a b c) → Quad
  | [] => scalar 0
  | t :: ts => (t.D.eval r t.source).add (eval r ts)

theorem val_eval (r : ℕ) (ts : List (Term a b c)) :
    (eval r ts).val = ((act ts).encode r).val := by
  induction ts with
  | nil => simp [eval,act,Block.zero,Block.encode,val_horner]
  | cons t ts ih =>
    rw [eval,act,Block.val_plus,val_add,ih,Legs.val_eval,← Block.val_encode]

/-- The positive integer m is a common denominator of the incoming
terms, d the denominator of the proposed output. -/
def Check (r m d : ℕ) (ts : List (Term a b c)) (x : Block a b c) : Prop :=
  d * (act ts).limit + m * x.limit < r ∧
    scale d (eval r ts) = scale m (x.encode r)

instance (r m d : ℕ) (ts : List (Term a b c)) (x : Block a b c) :
    Decidable (Check r m d ts x) := by unfold Check; infer_instance

theorem Check.eq {r m d : ℕ} {ts : List (Term a b c)} {x : Block a b c}
    (h : Check r m d ts x) : ((act ts).times d).t = (x.times m).t := by
  refine pack_inj ((act ts).times d).bound (x.times m).bound h.1 ?_
  rw [← Block.val_encode,← Block.val_encode,Block.val_times,Block.val_times,← val_eval,
    ← val_scale,← val_scale,h.2]

theorem Check.sound {r m d : ℕ} {ts : List (Term a b c)} {x : Block a b c}
    (h : Check r m d ts x) (hm : m ≠ 0) (hd : d ≠ 0)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    ((act ts).t i j k).val / m = (x.t i j k).val / d := by
  have e := congrArg (fun f => (f i j k).val) h.eq
  simp only [Block.times,val_scale] at e
  rw [div_eq_div_iff (by exact_mod_cast hm) (by exact_mod_cast hd),mul_comm,mul_comm _ (m : ℂ)]
  exact e

end CatLib.MoritaClassification.Flat
