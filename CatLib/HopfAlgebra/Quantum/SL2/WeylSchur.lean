/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:54:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.WeylMatrix
public import CatLib.HopfAlgebra.Quantum.SL2.TraceDetection

/-! # Schur orthogonality and the negligible wall

Up to the wall the raising matrix is a single Jordan string. Its
commutant has constant diagonal, so its weighted trace is detected by
the quantum dimension. The argument includes the wall itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumSL2Generator QuantumGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] (q : kˣ)
local notation "Q" => quantumInteger k q
local notation "w" => weight q

theorem quantum_dimension (hq : (q : k) ≠ (q : k)⁻¹) (n : ℕ) :
    trace (act q n K) = Q (n+1) := by
  simp only [act,trace_diagonal]
  induction n with
  | zero => simp [wt,integer_one q hq]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hw (i : Fin (n+1)) : wt (n+1) i.succ = -1 + wt n i := by
      unfold wt
      simp only [Fin.val_succ]
      omega
    simp only [hw,weight_add,← Finset.mul_sum,ih,Nat.cast_succ]
    rw [quantumInteger_add q (↑n + 1) 1, integer_one q hq, mul_one,
      show wt (n + 1) 0 = n + (1 : ℤ) by simp [wt], add_comm]

variable {n m : ℕ}

theorem raise_mul (t : Matrix (Fin (n+1)) (Fin (m+1)) k)
    (i l : Fin (n+1)) (hi : i.val+1 = l.val) (j : Fin (m+1)) :
    (act q n E * t) i j = Q (n - (i.val : ℤ)) * t l j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ _),E_apply,ite_eq_left hi]
  exact fun b _ h => by rw [E_apply,ite_eq_right (by omega),zero_mul]

theorem mul_lower (t : Matrix (Fin (n+1)) (Fin (m+1)) k)
    (i : Fin (n+1)) (j l : Fin (m+1)) (hj : j.val + 1 = l.val) :
    (t * act q m F) i j = t i l * Q l.val := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ _),F_apply,ite_eq_left hj]
  exact fun b _ h => by rw [F_apply,ite_eq_right (by omega),mul_zero]

variable (hn : ∀ j : ℕ, 0 < j → j ≤ n → quantumInteger k q j ≠ 0)
include hn

theorem diagonal_eq (t : Matrix (Fin (n+1)) (Fin (n+1)) k)
    (e : t * act q n E = act q n E * t) (i : Fin (n+1)) : t i i = t 0 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have h : Q ((n : ℤ)-i.val) ≠ 0 := by
      rw [← Nat.cast_sub (show i.val ≤ n by omega)]
      exact hn _ (by omega) (by omega)
    have c := congrFun (congrFun e i.castSucc) i.succ
    rw [raise_mul q t i.castSucc i.succ rfl, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _)] at c
    · rw [E_apply,ite_eq_left (show i.castSucc.val+1 = i.succ.val from rfl), ih, mul_comm] at c
      exact mul_left_cancel₀ h c.symm
    · exact fun b _ hb => by rw [E_apply,ite_eq_right (show b.val+1 ≠ i.succ.val from fun e => hb (Fin.ext (Nat.succ.inj e))),mul_zero]

theorem trace_zero (hq : (q : k) ≠ (q : k)⁻¹) (wall : Q (n+1) = 0) :
    TraceZero (act q n) 1 := by
  intro t ht
  rw [Matrix.mul_one]
  have e : trace (act q n K * t) = trace (act q n K) * t 0 0 := by
    simp only [act,trace,diag_apply, diagonal_mul,diagonal_apply_eq, diagonal_eq q hn t ht,
      Finset.sum_mul]
  rw [e,quantum_dimension q hq,wall,zero_mul]

theorem scalar (t : Matrix (Fin (n+1)) (Fin (n+1)) k)
    (h : DividedIntertwines (moduleData q n) (moduleData q n) t) :
    ∃ r, t = (r : k) • 1 := by
  refine ⟨t 0 0,?_⟩
  ext i j
  by_cases e : i = j
  · subst j
    simpa using diagonal_eq q hn t (h.basic E).symm i
  · have hz : t i j = 0 := by
      by_contra hz
      have hw := h.weights i j hz
      simp only [moduleData,wt] at hw
      omega
    simp [hz,e]


theorem disjoint (hm : ∀ j : ℕ, 0 < j → j ≤ m → Q j ≠ 0)
    (hne : n ≠ m) (t : Matrix (Fin (n+1)) (Fin (m+1)) k)
    (h : DividedIntertwines (moduleData q n) (moduleData q m) t) :
    t = 0 := by
  ext i j
  change t i j = 0
  induction j using Fin.induction generalizing i with
  | zero =>
    cases i using Fin.cases with
    | zero =>
      by_contra ht
      have e := h.weights 0 0 ht
      simp [moduleData,wt] at e
      exact hne e
    | succ i =>
      have hi : Q ((n : ℤ) - i.castSucc.val) ≠ 0 := by
        rw [← Nat.cast_sub (show i.castSucc.val ≤ n by omega)]
        exact hn _ (by simp) (by omega)
      have e : (act q n E * t) i.castSucc 0 = (t * act q m E) i.castSucc 0 :=
        congrFun (congrFun (h.basic E) _) _
      rw [raise_mul q t i.castSucc i.succ rfl] at e
      apply (mul_eq_zero.mp (e.trans ?_)).resolve_left hi
      simp [Matrix.mul_apply,E_apply]
  | succ j ih =>
    have e : (t * act q m F) i j.castSucc = (act q n F * t) i j.castSucc :=
      congrFun (congrFun (h.basic F).symm _) _
    rw [mul_lower q t i j.castSucc j.succ rfl] at e
    apply (mul_eq_zero.mp (e.trans ?_)).resolve_right
    · exact hm _ (by simp) (by omega)
    · simp [Matrix.mul_apply,ih]

end CatLib.QuantumSL2.Weyl
