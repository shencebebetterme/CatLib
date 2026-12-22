/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:57:42 +08:00
-/
module

public import CatLib.Modular.WZW.TypeAPhase
public import CatLib.Modular.WZW.CharacterGrading

/-! # The type A weight pairing modulo the integers -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Fin (n+1)

local notation "L" => Fin n → ℤ

/-- The row lengths, with the last row set to zero. -/
def rows (x : L) (j : J) : ℤ := ∑ i : Fin n, if j.val ≤ i.val then x i else 0

def boxes (x : L) : ℤ := ∑ i : Fin n, (i.val+1 : ℤ)*x i

theorem rows_sum (x : L) : ∑ j : J, rows x j = boxes x := by
  unfold rows boxes
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e : (univ.filter fun j : J => j.val ≤ i.val) = Iic i.castSucc := by
    ext j
    simp [Fin.le_def]
  rw [e, Fin.card_Iic]
  simp

theorem rows_step (x : L) (i : Fin n) : rows x i.castSucc - rows x i.succ = x i := by
  unfold rows
  rw [← sum_sub_distrib,sum_eq_single i]
  · simp
  · intro j _ ne
    simp only [Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> omega
  · simp

theorem rows_decompose (x : L) : ∑ i : J, rows x i • eps i = x := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eps, mul_sub, mul_ite, mul_one,
    mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  exact rows_step _ _

theorem pair_letter (x : L) (j : J) :
    pair hn x (eps j) = rows x j - boxes x / ((n : ℝ)+1) := by
  have e : pair hn x (eps j) = pair hn (eps j) x :=
    (T).levelForm.symmetric.eq _ _
  rw [e]
  conv_lhs => arg 2; rw [← rows_decompose x]
  simp only [map_sum,map_zsmul]
  simp only [zsmul_eq_mul,pair_eps,mul_add,sum_add_distrib,mul_ite,
    mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,← sum_mul,← Int.cast_sum,rows_sum]
  ring

/-- Equation (44), including the omitted integral part. -/
theorem pair_formula (x y : L) :
    pair hn x y = ((∑ j : J, rows x j * rows y j : ℤ) : ℝ) -
      boxes x * (boxes y : ℝ) / (n+1) := by
  conv_lhs => arg 2; rw [← rows_decompose y]
  simp only [map_sum,map_zsmul]
  simp only [zsmul_eq_mul,pair_letter,mul_sub,sum_sub_distrib,
    ← sum_mul,← Int.cast_sum,rows_sum]
  push_cast
  rw [show (∑ j : J, (rows y j : ℝ)*rows x j) = ∑ j : J, (rows x j : ℝ)*rows y j by
    exact sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem pair_degree (x : L) (a : Weight (T) k) (i : a.alcoveModule.Index) :
    ∃ z : ℤ, pair hn x (a.alcoveModule.p.degree i) = pair hn x a.degree + z := by
  let H := AddSubgroup.zmultiples (1 : ℝ)
  let p := (QuotientAddGroup.mk' H).comp (pair hn x)
  have hp (j : Fin n) : p ((T).cartan j) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [pair_cartan]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨x j,by simp⟩
  have d := Weight.basis_grading (t := T) p hp a i
  have h : pair hn x (a.alcoveModule.p.degree i) - pair hn x a.degree ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' H (_ - _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr d
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  simp only [zsmul_eq_mul,mul_one] at hz
  exact ⟨z,by rw [hz]; abel⟩

end CatLib.WZW.TypeA
