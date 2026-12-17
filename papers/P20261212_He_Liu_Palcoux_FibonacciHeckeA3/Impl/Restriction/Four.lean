/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PivotGrams
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.TraceValues

/-! # The four-pivot coefficients of Theorems 3.1 and 4.3

The supported S columns determine every restriction row in terms of
the four pivots and the restriction of the tensor unit. The first S
column and the second twist moment then give the dimension and indicator.
-/

@[expose] public section
namespace CatLib.MoritaClassification.FourPivot
open Traces
open scoped goldenRatio

def base : FourPivot → Fin 29 → ℤ
  | .eight => ![1,1,3,0,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | .regular => ![1,1,3,0,-1,3,3,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def V : FourPivot → Fin 4 → Fin 29 → ℤ
  | .eight =>
    ![![0,1,0,2,1,3,3,3,3,0,1,1,1,1,1,0,2,0,2,0,0,0,0,0,0,0,0,0,0],
      ![0,0,-1,0,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
      ![0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0],
      ![0,1,1,1,0,1,1,1,1,0,0,0,1,0,1,0,1,0,1,1,1,1,1,1,1,1,1,1,1]]
  | .regular =>
    ![![0,1,0,2,1,0,0,0,0,0,1,1,1,1,1,0,2,0,2,0,0,0,0,0,0,0,0,0,0],
      ![0,0,-1,0,1,-1,-1,-1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
      ![0,1,1,1,0,1,1,1,1,0,0,0,1,0,1,0,1,0,1,1,1,1,1,1,1,1,1,1,1],
      ![0,1,1,0,0,1,1,1,1,0,1,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0]]

def a : FourPivot → Fin 4 → ℤ
  | .eight => ![4,1,0,1]
  | .regular => ![1,-1,1,1]

def b : FourPivot → Fin 4 → ℤ
  | .eight => ![1,0,1,2]
  | .regular => ![1,0,2,1]

def indicator : FourPivot → Fin 4 → ℤ
  | .eight => ![-2,-1,1,0]
  | .regular => ![1,1,0,0]

private def scale (n : ℤ) (x : ℤ × ℤ) := (n * x.1, n * x.2)

set_option maxHeartbeats 1800000 in
theorem relation (d : FourPivot) (j : Fin 29) (k : Fin 7) (hk : d.m (twistOne k) ≠ 0) :
    scaledS j k = d.base j * scaledS 0 k + ∑ r, d.V r j * scaledS (d.label r) k := by
  have cert : ∀ D : FourPivot, ∀ i l, D.m (twistOne l) ≠ 0 →
      scaledSKey i l = scale (D.base i) (scaledSKey 0 l) +
        ∑ r, scale (D.V r i) (scaledSKey (D.label r) l) := by
    intro D
    cases D <;> decide +kernel
  unfold scaledS
  rw [cert d j k hk]
  simp only [Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, scale]
  push_cast
  ring

theorem dim_entry (d : FourPivot) (r : Fin 4) :
    ∑ j, scaledS j 0 * (d.V r j : ℝ) = 60 * (d.a r + d.b r * φ) := by
  have cert : ∀ D : FourPivot, ∀ p : Fin 4,
      (∑ j, (scaledSKey j 0).1 * D.V p j) = 60 * D.a p ∧
      (∑ j, (scaledSKey j 0).2 * D.V p j) = 60 * D.b p := by
    intro D
    cases D <;> decide +kernel
  calc
    _ = ((∑ j, (scaledSKey j 0).1 * d.V r j : ℤ) : ℝ) +
        ((∑ j, (scaledSKey j 0).2 * d.V r j : ℤ) : ℝ) * φ := by
      simp only [scaledS, Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [(cert d r).1,(cert d r).2]; push_cast; ring

private def phase₂ (j : Fin 29) : Fin 60 := ⟨(twistExponent j * 2) % 60, Nat.mod_lt _ (by decide)⟩

private def term (j : Fin 29) (i : Fin 16) : ℤ :=
  let x := scaledSKey j 0
  let w := phase₂ j
  (x.1 + x.2) * powers w i + x.2 * (powers (w + 12) i + powers (w + 48) i)

variable {z : ℂ} (prim : IsPrimitiveRoot z 60) (emb : (φ : ℂ) = 1 + z^12 + z^48)

include prim emb in
private theorem eval_term (j : Fin 29) :
    eval z (term j) = (z ^ twistExponent j)^2 * scaledS j 0 := by
  let x := scaledSKey j 0
  let w := phase₂ j
  have eq : eval z (term j) =
      ((x.1 : ℂ) + x.2) * eval z (powers w) +
      x.2 * (eval z (powers (w + 12)) + eval z (powers (w + 48))) := by
    simp only [eval, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [term, w, x]
    push_cast
    ring
  have pow : z ^ w.val = (z ^ twistExponent j)^2 := by
    rw [← pow_mul]
    exact (pow_eq_pow_mod _ prim.pow_eq_one).symm
  rw [eq, eval_add prim w 12, eval_add prim w 48, eval_pow prim, pow]
  simp only [x, scaledS, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, emb,
    show (12 : Fin 60).val = 12 from rfl, show (48 : Fin 60).val = 48 from rfl]
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem check (d : FourPivot) (r : Fin 4) : ∀ i,
    ∑ j, term j i * d.V r j = if i = 0 then 60 * d.indicator r else 0 := by
  cases d <;> fin_cases r <;> decide +kernel

include prim emb in
theorem indicator_entry (d : FourPivot) (r : Fin 4) :
    ∑ j, (z ^ twistExponent j)^2 * (scaledS j 0 : ℂ) * d.V r j = 60 * (d.indicator r : ℂ) := by
  simp_rw [← eval_term prim emb]
  unfold eval
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (i : Fin 16) : ∑ j, (term j i : ℂ) * z ^ i.val * d.V r j =
      (if i = 0 then 60 * (d.indicator r : ℂ) else 0) * z ^ i.val := by
    simp_rw [mul_right_comm _ (z ^ i.val), ← Finset.sum_mul, ← Int.cast_mul, ← Int.cast_sum,
      check d r]
    split <;> simp
  simp [h]

end CatLib.MoritaClassification.FourPivot
