/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.LinearAlgebra.Radix
public import CatLib.FusionCategory.Dimension.GoldenRatio
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX5

/-! # Radix checks for tensors over the integral basis of the connection

The four scalar channels represent the basis 1, φ, i, φi. Each channel
of a three-index tensor is packed independently. Distinct exponents
and an explicit bound on each integer residual turn equality of packed
values into coordinatewise equality, including for negative entries.
-/

@[expose] public section
namespace CatLib.MoritaClassification.AlgebraX5.Quad
open scoped goldenRatio
open Finset
set_option maxHeartbeats 750000

def coord (x : Quad) : Fin 4 → ℤ := ![x.a,x.b,x.c,x.d]

theorem coord_inj {x y : Quad} (h : ∀ i, x.coord i = y.coord i) : x = y := by
  cases x
  cases y
  congr
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3

theorem val_inj {x y : Quad} (h : x.val = y.val) : x = y := by
  have re := congrArg Complex.re h
  have im := congrArg Complex.im h
  simp [val] at re im
  obtain ⟨a,b⟩ := GoldenRatio.coeff re
  obtain ⟨c,d⟩ := GoldenRatio.coeff im
  cases x
  cases y
  congr

def scale (m : ℕ) (x : Quad) : Quad := ⟨m*x.a,m*x.b,m*x.c,m*x.d⟩

def total : (n : ℕ) → (Fin n → Quad) → Quad
  | 0, _ => scalar 0
  | n+1, f => (f 0).add (total n fun i => f i.succ)

theorem coord_add (x y : Quad) (i : Fin 4) :
    (x.add y).coord i = x.coord i + y.coord i := by fin_cases i <;> rfl

theorem coord_scale (m : ℕ) (x : Quad) (i : Fin 4) :
    (scale m x).coord i = (m : ℤ) * x.coord i := by fin_cases i <;> rfl

theorem coord_total (n : ℕ) (f : Fin n → Quad) (i : Fin 4) :
    (total n f).coord i = ∑ j, (f j).coord i := by
  induction n with
  | zero => simp; fin_cases i <;> rfl
  | succ n ih => rw [total,coord_add,ih,Fin.sum_univ_succ]

theorem val_scale (m : ℕ) (x : Quad) : (scale m x).val = (m : ℂ) * x.val := by
  simp only [scale,val,Int.cast_mul,Int.cast_natCast]
  ring

theorem val_total (n : ℕ) (f : Fin n → Quad) : (total n f).val = ∑ i, (f i).val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,val_add,ih,Fin.sum_univ_succ]

def Bound (x : Quad) (b : ℕ) : Prop := ∀ i, |x.coord i| ≤ (b : ℤ)

theorem Bound.add {x y : Quad} {a b : ℕ} (h : x.Bound a) (k : y.Bound b) :
    (x.add y).Bound (a+b) := by
  intro i
  rw [coord_add,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h i) (k i))

theorem Bound.scale {x : Quad} {a : ℕ} (h : x.Bound a) (m : ℕ) :
    (Quad.scale m x).Bound (m*a) := by
  intro i
  rw [coord_scale,Nat.cast_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

theorem Bound.mul {x y : Quad} {a b : ℕ} (h : x.Bound a) (k : y.Bound b) :
    (x.mul y).Bound (6*a*b) := by
  have e (i j : Fin 4) : |x.coord i * y.coord j| ≤ (a : ℤ) * b := by
    rw [abs_mul]
    exact mul_le_mul (h i) (k j) (abs_nonneg _) (Nat.cast_nonneg _)
  have f (i j l : Fin 4) : |x.coord i * (y.coord j + y.coord l)| ≤
      (a : ℤ)*b + a*b := by rw [mul_add]; exact (abs_add_le _ _).trans (add_le_add (e _ _) (e _ _))
  have g : 0 ≤ (a : ℤ)*b := by positivity
  intro i
  have p := e 0 0
  have q := e 1 1
  have r := e 2 2
  have s := e 3 3
  have t := e 0 1
  have u := f 1 0 1
  have v := e 2 3
  have w := f 3 2 3
  have p' := e 0 2
  have q' := e 1 3
  have r' := e 2 0
  have s' := e 3 1
  have t' := e 0 3
  have u' := f 1 2 3
  have v' := e 2 1
  have w' := f 3 0 1
  clear h k e f
  unfold Quad.mul
  fin_cases i <;> norm_num [coord,abs_le,mul_assoc,-abs_mul] at * <;> omega

theorem Bound.total {n a : ℕ} {f : Fin n → Quad} (h : ∀ i, (f i).Bound a) :
    (Quad.total n f).Bound (n*a) := by
  intro i
  rw [coord_total]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h j i)).trans ?_)
  simp

abbrev Tensor (n m l : ℕ) := Fin n → Fin m → Fin l → Quad

variable {n m l : ℕ}

def pack (b : ℕ) (x : Tensor n m l) : Quad :=
  total n fun i => total m fun j => total l fun k =>
    scale (b ^ (i.val + n * (j.val + m*k.val))) (x i j k)

theorem pack_inj {b u v : ℕ} {x y : Tensor n m l}
    (hx : ∀ i j k, (x i j k).Bound u) (hy : ∀ i j k, (y i j k).Bound v)
    (big : u + v < b) (h : (pack b x).val = (pack b y).val) : x = y := by
  funext i j k
  apply coord_inj
  intro a
  apply sub_eq_zero.mp
  have h' := congrArg (fun t => coord t a) (val_inj h)
  simp only [pack,coord_total,coord_scale,Nat.cast_pow] at h'
  refine Radix.grid (x := fun i j k => (x i j k).coord a - (y i j k).coord a)
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt big)) ?_ ?_ i j k
  · intro p q r
    apply (abs_sub _ _).trans_lt
    exact lt_of_le_of_lt (add_le_add (hx p q r a) (hy p q r a)) (by exact_mod_cast big)
  · simp only [mul_sub,Finset.sum_sub_distrib,sub_eq_zero,mul_comm _ ((b : ℤ) ^ _)]
    exact h'

end CatLib.MoritaClassification.AlgebraX5.Quad
