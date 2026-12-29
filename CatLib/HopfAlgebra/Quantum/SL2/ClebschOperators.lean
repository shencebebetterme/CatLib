/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:47:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.ClebschGordan

/-! # Root operators on two adjacent weight strings

Extend coefficients to integer indices so the same recurrence works
at both ends of a finite string. Only the two exterior columns are
required to vanish. The exterior rows have zero quantum coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumSL2Generator QuantumGroup
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] (q : kˣ) {n m : ℕ}
local notation "Q" => quantumInteger k q
local notation "w" => weight q

private theorem raise_sum (i : Fin (n+1)) (a : ℤ → k) (ha : i.val = n → a (n+1) = 0) :
    (∑ j : Fin (n+1), if i.val+1 = j.val then a j.val else 0) = a (i.val+1) := by
  by_cases h : i.val = n
  · rw [h,ha h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  let t : Fin (n+1) := ⟨i.val+1,by omega⟩
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · simp [t]
  · exact fun j _ hj => ite_eq_right (fun e => hj (Fin.ext e.symm))

private theorem lower_sum (i : Fin (n+1)) (a : ℤ → k) (ha : i.val = 0 → a (-1) = 0) :
    (∑ j : Fin (n+1), if j.val+1 = i.val then a j.val else 0) = a (i.val-1) := by
  by_cases h : i.val = 0
  · simp [h,ha h]
  let t : Fin (n+1) := ⟨i.val-1,by omega⟩
  have ht : t.val + 1 = i.val := by dsimp [t]; omega
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · rw [ite_eq_left ht,show (t.val : ℤ) = i.val - 1 by omega]
  · exact fun j _ hj => ite_eq_right (fun e => hj (Fin.ext (by omega)))

variable (n m) (a : ℤ → Fin 2 → ℤ → k)

def pairMatrix : Matrix (Fin (n+1) × Fin 2) (Fin (m+1)) k :=
  Matrix.of fun i j => a i.1.val i.2 j.val

theorem E_left (i : Fin (n+1)) (s : Fin 2) (j : Fin (m+1)) :
    (tensor (act q n) (standardAction q) E * pairMatrix n m a) (i,s) j =
      Q (n - (i.val : ℤ)) * (if s = 0 then (q : k) else (q : k)⁻¹) *
        a (i.val+1) s j.val + (if s = 0 then a i.val 1 j.val else 0) := by
  rw [tensor,Matrix.add_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · simp only [kroneckerMap_apply,standardAction,diagonal_apply,pairMatrix,of_apply,
      E_apply, mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have u := raise_sum i (fun t => Q ((n : ℤ) - i.val) *
      (if s = 0 then (q : k) else (q : k)⁻¹) * a t s j.val) (by intro h; simp [h])
    by_cases hs : s = 0 <;> simpa only [hs,ite_false,ite_true] using u
  · simp [kroneckerMap_apply,standardAction,Matrix.single_apply,pairMatrix,Matrix.one_apply,
      Fin.sum_univ_two,ite_mul,mul_ite,eq_comm]

theorem F_left (i : Fin (n+1)) (s : Fin 2) (j : Fin (m+1)) :
    (tensor (act q n) (standardAction q) F * pairMatrix n m a) (i,s) j =
      Q i.val * a (i.val-1) s j.val +
        (if s = 1 then w (-wt n i) * a i.val 0 j.val else 0) := by
  rw [tensor,Matrix.add_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · simp only [kroneckerMap_apply,Matrix.one_apply,pairMatrix,of_apply,
      F_apply, mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact lower_sum i (fun t => Q i.val * a t s j.val) (by intro h; simp [h])
  · simp [act,kroneckerMap_apply,standardAction,Matrix.single_apply,pairMatrix,diagonal_apply,
      Fin.sum_univ_two,ite_mul,mul_ite,eq_comm]

theorem E_right (h : ∀ i : Fin (n+1), ∀ s, a i.val s (-1) = 0)
    (i : Fin (n+1)) (s : Fin 2) (j : Fin (m+1)) :
    (pairMatrix n m a * act q m E) (i,s) j =
      a i.val s (j.val-1) * Q (m - ((j.val : ℤ)-1)) := by
  rw [Matrix.mul_apply]
  simp only [pairMatrix,of_apply,E_apply,mul_ite,mul_zero]
  exact lower_sum j (fun t => a i.val s t * Q ((m : ℤ) - t)) (by intro; simp [h])

theorem F_right (h : ∀ i : Fin (n+1), ∀ s, a i.val s (m+1) = 0)
    (i : Fin (n+1)) (s : Fin 2) (j : Fin (m+1)) :
    (pairMatrix n m a * act q m F) (i,s) j =
      a i.val s (j.val+1) * Q (j.val+1) := by
  rw [Matrix.mul_apply]
  simp only [pairMatrix,of_apply,F_apply,mul_ite,mul_zero]
  exact raise_sum j (fun t => a i.val s t * Q t) (by intro; simp [h])

end CatLib.QuantumSL2.Weyl
