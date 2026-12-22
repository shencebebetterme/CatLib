/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:42:57 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols

/-! # Invertibility of the Izumi–Xu associator

Both composites of the forward and reverse tables give the Kronecker
matrix on their respective ordered fusion paths.
-/

@[expose] public section
namespace CatLib.IzumiXu
open Coeff

def delta (x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  if (x,i,j) = (y,k,l) then times scale scale else 0

def leftComposite (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  sumLabels fun z => sum (multiplicity b c z) fun u => sum (multiplicity a z t) fun v =>
    times (numerator a b c t x i j z u v) (inverseNumerator a b c t y k l z u v)

def rightComposite (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  sumLabels fun z => sum (multiplicity a b z) fun u => sum (multiplicity z c t) fun v =>
    times (inverseNumerator a b c t z u v x i j) (numerator a b c t z u v y k l)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem left_integer : ∀ (a b c t x : Label) (i : Fin (multiplicity a b x))
    (j : Fin (multiplicity x c t)) (y : Label) (k : Fin (multiplicity a b y)) (l : Fin (multiplicity y c t)),
    leftComposite a b c t x i j y k l = delta x i j y k l := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem right_integer : ∀ (a b c t x : Label) (i : Fin (multiplicity b c x))
    (j : Fin (multiplicity a x t)) (y : Label) (k : Fin (multiplicity b c y)) (l : Fin (multiplicity a y t)),
    rightComposite a b c t x i j y k l = delta x i j y k l := by decide +kernel

private theorem value_delta (x : Label) (i j : ℕ) (y : Label) (k l : ℕ) :
    value (delta x i j y k l) = if (x,i,j) = (y,k,l) then 324 else 0 := by
  unfold delta; split <;> norm_num [value_times]

theorem left_inverse (a b c t x : Label) (i : Fin (multiplicity a b x)) (j : Fin (multiplicity x c t))
    (y : Label) (k : Fin (multiplicity a b y)) (l : Fin (multiplicity y c t)) :
    (∑ z : Label, ∑ u : Fin (multiplicity b c z), ∑ v : Fin (multiplicity a z t),
      F a b c t x i j z u v * G a b c t y k l z u v) =
      if (x,i.val,j.val) = (y,k.val,l.val) then 1 else 0 := by
  have h := congrArg value (left_integer a b c t x i j y k l)
  simp only [leftComposite, value_sumLabels, value_sum, value_times, value_delta] at h
  simp_rw [F, G, div_mul_div_comm, ← Finset.sum_div]
  rw [h]; split <;> norm_num

theorem right_inverse (a b c t x : Label) (i : Fin (multiplicity b c x)) (j : Fin (multiplicity a x t))
    (y : Label) (k : Fin (multiplicity b c y)) (l : Fin (multiplicity a y t)) :
    (∑ z : Label, ∑ u : Fin (multiplicity a b z), ∑ v : Fin (multiplicity z c t),
      G a b c t z u v x i j * F a b c t z u v y k l) =
      if (x,i.val,j.val) = (y,k.val,l.val) then 1 else 0 := by
  have h := congrArg value (right_integer a b c t x i j y k l)
  simp only [rightComposite, value_sumLabels, value_sum, value_times, value_delta] at h
  simp_rw [F, G, div_mul_div_comm, ← Finset.sum_div]
  rw [h]; split <;> norm_num

end CatLib.IzumiXu
