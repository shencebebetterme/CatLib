/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:48:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.ClebschOperators
import Mathlib.Tactic.FinCases

/-! # The fundamental Clebsch–Gordan inclusions are intertwiners

The identities use only the two addition rules for quantum integers.
They also hold at the first wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumSL2Generator QuantumGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] (q : kˣ) (n : ℕ)
local notation "Q" => quantumInteger k q
local notation "w" => weight q

private def U (i : ℤ) (s : Fin 2) (j : ℤ) : k :=
  if i + s.val = j then if s = 0 then 1 else w (i - (n+1)) else 0

private def D (i : ℤ) (s : Fin 2) (j : ℤ) : k :=
  if i + s.val = j + 1 then
    if s = 0 then Q i else -(w (i+1) * Q (n+1-i)) else 0

private theorem up_eq : up q n = pairMatrix (n+1) (n+2) (U q n) := by
  ext ⟨i,s⟩ j
  fin_cases s <;> simp [pairMatrix, U, up, deg, top, remaining]
  all_goals split_ifs <;> first | omega | congr 1
  all_goals omega

private theorem down_eq : down q n = pairMatrix (n+1) n (D q n) := by
  ext ⟨i,s⟩ j
  fin_cases s <;> simp [pairMatrix, D, down, deg, bottom, remaining]
  all_goals split_ifs <;> first | omega | congr 3
  all_goals omega

variable (hq : (q : k) ≠ (q : k)⁻¹)
include hq

theorem step_left (x : ℤ) :
    Q (x+1) = (q : k) * Q x + w (-x) := by
  rw [add_comm, quantumInteger_add, integer_one q hq,mul_one, weight_eq q 1,zpow_one, add_comm]

theorem step_right (x : ℤ) :
    (q : k) * Q (x+1) = Q x + w (x+1) := by
  rw [quantumInteger_add,integer_one q hq,mul_one,mul_add,← mul_assoc,
    weight_eq q (-1),zpow_neg_one,mul_inv_cancel₀ q.ne_zero,one_mul,weight_add,
    weight_eq q 1,zpow_one,mul_comm (q : k)]

omit hq in
private theorem weight_pred (t : ℤ) : (q : k)⁻¹ * w t = w (t-1) := by
  rw [sub_eq_add_neg,add_comm,weight_add,weight_eq q (-1),zpow_neg_one]

private theorem up_E :
    tensor (act q (n+1)) (standardAction q) E * up q n =
      up q n * act q (n+2) E := by
  rw [up_eq]
  ext ⟨i,s⟩ j
  rw [E_left, E_right]
  · fin_cases s <;> simp [U,mul_ite,ite_mul] <;> split_ifs <;> try omega
    all_goals try ring1
    · rw [show (n : ℤ)+2-(j.val-1) = (n+1-i.val)+1 by omega, step_left q hq, neg_sub]
      ring
    · rw [mul_assoc,weight_pred, show (i.val : ℤ)-n-1 = i.val-(n+1 : ℤ) by ring,
        show (n : ℤ)+2-(j.val-1) = n+1-i.val by omega]
      ring
  · intro i s
    exact ite_eq_right (by omega)


private theorem down_E :
    tensor (act q (n+1)) (standardAction q) E * down q n =
      down q n * act q n E := by
  rw [down_eq]
  ext ⟨i,s⟩ j
  rw [E_left, E_right]
  · fin_cases s <;> simp [D,mul_ite,ite_mul] <;> split_ifs <;> try omega
    all_goals try ring1
    · rw [mul_assoc,step_right q hq,show (n : ℤ)-(j.val-1) = n+1-i.val by omega]
      ring
    · rw [mul_assoc, ← mul_assoc (q : k)⁻¹,weight_pred,add_sub_cancel_right,
        show (n : ℤ)-(j.val-1) = n-i.val by omega]
      ring
  · intro i s
    fin_cases s <;> simp [D] <;> intro h
    · simp [h]
    · omega

private theorem up_F :
    tensor (act q (n+1)) (standardAction q) F * up q n =
      up q n * act q (n+2) F := by
  rw [up_eq]
  ext ⟨i,s⟩ j
  rw [F_left, F_right]
  · fin_cases s <;> simp [U,mul_ite,ite_mul,wt] <;> split_ifs <;> try omega
    all_goals try ring1
    · congr 1
    · rw [show (j.val : ℤ) = i.val by omega, quantumInteger_add q _ 1,integer_one q hq,
        mul_one,mul_add,← mul_assoc, ← weight_add,← weight_add,
        show (i.val : ℤ)-(n+1 : ℤ)+ -1 = i.val-1-(n+1 : ℤ) by ring,
        show (i.val : ℤ)-(n+1 : ℤ)+i.val = 2*i.val-(n+1 : ℤ) by ring]
      ring
  · intro i s
    exact ite_eq_right (by omega)

private theorem down_F :
    tensor (act q (n+1)) (standardAction q) F * down q n =
      down q n * act q n F := by
  rw [down_eq]
  ext ⟨i,s⟩ j
  rw [F_left, F_right]
  · fin_cases s <;> simp [D,mul_ite,ite_mul,wt] <;> split_ifs <;> try omega
    all_goals try ring1
    · rw [show (i.val : ℤ)-1 = j.val+1 by omega]
    · rw [show (n : ℤ)+1-(i.val-1) = n+1-i.val+1 by ring, step_left q hq,
        show (j.val : ℤ)+1 = i.val by omega,
        show 2*(i.val : ℤ)- (n+1 : ℤ) = i.val + -(n+1-i.val : ℤ) by ring,
        weight_add,weight_add,weight_eq q 1,zpow_one]
      ring
  · intro i s
    fin_cases s <;> simp [D]
    · omega
    · intro h
      simp [show (n : ℤ)+1-i.val = 0 by omega]


omit hq in
theorem up_weights (i : Pair n) (j : Fin (n+3)) (h : up q n i j ≠ 0) :
    wt (n+1) i.1 + (std q).wt i.2 = wt (n+2) j := by
  have e : deg i = j.val := by
    by_contra hn
    simp [up,hn] at h
  unfold deg at e
  simp only [std,wt]
  split <;> omega

omit hq in
theorem down_weights (i : Pair n) (j : Fin (n+1)) (h : down q n i j ≠ 0) :
    wt (n+1) i.1 + (std q).wt i.2 = wt n j := by
  have e : deg i = j.val+1 := by
    by_contra hn
    simp [down,hn] at h
  unfold deg at e
  simp only [std,wt]
  split <;> omega

omit hq in
private theorem cartan {m : ℕ} (A : Matrix (Pair n) (Fin (m+1)) k)
    (h : ∀ i j, A i j ≠ 0 → wt (n+1) i.1 + (std q).wt i.2 = wt m j) :
    tensor (act q (n+1)) (standardAction q) K * A = A * act q m K ∧
    tensor (act q (n+1)) (standardAction q) Kinv * A = A * act q m Kinv := by
  have t : tensor (act q (n+1)) (standardAction q) K =
      diagonal (fun i : Pair n => w (wt (n+1) i.1 + (std q).wt i.2)) := by
    ext ⟨i,s⟩ ⟨j,t⟩
    simp [tensor, act, standardAction, std, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
      weight_add, Prod.mk.injEq]
    split_ifs <;> simp_all [weight_eq,mul_comm]
  have u : tensor (act q (n+1)) (standardAction q) Kinv =
      diagonal (fun i : Pair n => w (-(wt (n+1) i.1 + (std q).wt i.2))) := by
    ext ⟨i,s⟩ ⟨j,t⟩
    simp [tensor, act, standardAction, std, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
      weight_add, Prod.mk.injEq]
    split_ifs <;> simp_all [weight_eq,mul_comm]
  rw [t,u]
  constructor <;> ext i j <;> simp only [act,diagonal_mul,mul_diagonal] <;>
    by_cases hij : A i j = 0
  all_goals first | rw [h i j hij,mul_comm] | simp [hij]

theorem up_basic :
    Intertwines (tensor (act q (n+1)) (standardAction q)) (act q (n+2)) (up q n)
  | E => up_E q n hq
  | F => up_F q n hq
  | K => (cartan q n _ (up_weights q n)).1
  | Kinv => (cartan q n _ (up_weights q n)).2

theorem down_basic :
    Intertwines (tensor (act q (n+1)) (standardAction q)) (act q n) (down q n)
  | E => down_E q n hq
  | F => down_F q n hq
  | K => (cartan q n _ (down_weights q n)).1
  | Kinv => (cartan q n _ (down_weights q n)).2

end CatLib.QuantumSL2.Weyl
