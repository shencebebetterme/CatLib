/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Blocks

/-! # Computable counts for horizontal composite paths -/

@[expose] public section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Connection Flat

/-- Ordered sum avoids constructing an unordered finite set in the kernel. -/
def sumN : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + sumN n (fun i => f i.succ)

theorem sumN_eq (n : ℕ) (f : Fin n → ℕ) : sumN n f = ∑ j, f j := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Fin.sum_univ_succ]

def counted (d e f : Size) (x : Vertex) :=
  ∀ y, f x y = sumN 28 fun j => d x j * e j y

instance (d e f : Size) (x : Vertex) : Decidable (counted d e f x) := by
  unfold counted
  infer_instance

theorem counted.sound {d e f : Size} (h : ∀ x, counted d e f x) (x y : Vertex) :
    f x y = ∑ j, d x j * e j y := (h x y).trans (sumN_eq _ _)

end CatLib.MoritaClassification.Horizontal
