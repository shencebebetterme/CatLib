/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:03:15 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import CatLib.LinearAlgebra.RootedGraph.Abelian

/-! # Characteristic determinants along a growing tail -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
private theorem det_leaf {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (r : ∀ j : Fin n, A 0 j.succ.succ = 0)
    (c : ∀ i : Fin n, A i.succ.succ 0 = 0)
    (a : A 0 (Fin.succ 0) = -1) (b : A (Fin.succ 0) 0 = -1) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      (A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
  let M := A.submatrix Fin.succ (Fin.succ (0 : Fin (n+1))).succAbove
  have minor : M.det =
      -(A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
    rw [det_succ_column_zero,Fin.sum_univ_succ]
    have eq : M.submatrix (Fin.succAbove 0) Fin.succ =
        A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ) := by
      ext i j
      simp only [M,submatrix_apply,Fin.zero_succAbove,Fin.succ_succAbove_succ]
    rw [eq]
    simp only [M,submatrix_apply,Fin.succ_succAbove_zero,c,b,Fin.val_zero,pow_zero,
      mul_zero,zero_mul,sum_const_zero,add_zero,one_mul,neg_one_mul]
  rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [r,a,Fin.val_succ,Fin.val_zero,pow_zero,zero_add,pow_one,mul_zero,zero_mul,
    sum_const_zero,add_zero,neg_mul_neg,one_mul,sub_eq_add_neg]
  exact congrArg₂ (· + ·) (by rw [show Fin.succAbove (0 : Fin (n+2)) = Fin.succ from funext Fin.zero_succAbove]) minor

def characteristic (x : ℂ) : ℂ := (x • (1 : Matrix G.V G.V ℂ) - G.adj.map Complex.ofReal).det

theorem characteristic_grow (x : ℂ) :
    G.grow.grow.characteristic x = x * G.grow.characteristic x - G.characteristic x := by
  let e := (Fintype.equivFin G.V).symm
  let f : Fin (Fintype.card G.V + 1) ≃ G.grow.V := (finSuccEquiv _).trans (Equiv.optionCongr e)
  let g : Fin (Fintype.card G.V + 2) ≃ G.grow.grow.V := (finSuccEquiv _).trans (Equiv.optionCongr f)
  let A := x • (1 : Matrix G.grow.grow.V G.grow.grow.V ℂ) - G.grow.grow.adj.map Complex.ofReal
  let M := A.submatrix g g
  have one : M.submatrix Fin.succ Fin.succ =
      (x • (1 : Matrix G.grow.V G.grow.V ℂ) - G.grow.adj.map Complex.ofReal).submatrix f f := by
    ext i j
    simp [M,A,g,grow,extended,Matrix.one_apply]
  have two : M.submatrix (fun i => i.succ.succ) (fun i => i.succ.succ) =
      (x • (1 : Matrix G.V G.V ℂ) - G.adj.map Complex.ofReal).submatrix e e := by
    ext i j
    simp [M,A,g,f,grow,extended,Matrix.one_apply]
  have h : M 0 0 = x := by simp [M,A,g,grow,extended]
  unfold characteristic
  refine (det_submatrix_equiv_self g A).symm.trans ?_
  have val : (finSuccEquiv (Fintype.card G.V+1)) 1 = some 0 := finSuccEquiv_succ 0
  have eq := det_leaf M (by simp [M,A,g,f,grow,extended,-Fin.succ_zero_eq_one])
    (by simp [M,A,g,f,grow,extended,-Fin.succ_zero_eq_one])
    (by simp [M,A,g,f,grow,extended,val])
    (by simp [M,A,g,f,grow,extended,val])
  rw [h,one,two,det_submatrix_equiv_self f,det_submatrix_equiv_self e] at eq
  exact eq

theorem characteristic_step (x : ℂ) (n : ℕ) :
    (G.tail (n+2)).characteristic x =
      x * (G.tail (n+1)).characteristic x - (G.tail n).characteristic x := by
  rw [tail_succ,tail_succ,characteristic_grow]

theorem characteristic_zero (x : ℂ) :
    G.characteristic x = 0 ↔ x ∈ spectrum ℂ (G.adj.map Complex.ofReal) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot.def,Matrix.eval_charpoly]
  have eq : x • (1 : Matrix G.V G.V ℂ) = Matrix.scalar G.V x := by
    ext i j
    simp [Matrix.one_apply,Matrix.diagonal_apply]
  rw [characteristic,eq]

theorem characteristic_ne (r : ℝ) (lt : G.perron.r < r) : G.characteristic r ≠ 0 := by
  intro e
  obtain ⟨v,nv,h⟩ := (mem_spectrum_iff_mulVec_eigen _ _).mp ((G.characteristic_zero _).mp e)
  have le := G.perron.dominates _ _ nv h
  rw [Complex.norm_real,Real.norm_eq_abs] at le
  exact lt.not_ge ((le_abs_self r).trans le)

end CatLib.RootedGraph
