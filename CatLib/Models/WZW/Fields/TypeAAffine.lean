/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:02:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.AffineLabels
public import CatLib.Models.WZW.Fields.TypeADimension

/-! # Cyclic coordinates for the vector fusion graph of type A -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "V" => exterior hn hk 1
local notation "O" => Weight.vacuum (T) k
local notation "J" => Fin (n+1)
local notation "L" => Weight (T) k

def step (j i : J) : ℤ := (if j+1 = i then 1 else 0) - (if j = i then 1 else 0)

theorem sum_step (j : J) : ∑ i, step j i = 0 := by
  simp [step,sum_sub_distrib]

theorem step_succ (j : J) (i : Fin n) : step j i.succ = eps j i := by
  have e : i.castSucc + 1 = i.succ := by
    ext
    rw [Fin.val_add_one_of_lt' (by simp)]
    rfl
  simp only [step,eps,← e,add_left_inj]

theorem vector_mult (a b : L) :
    mult (V) a b = if ∃ j : J, affineLabel b = affineLabel a + step j then 1 else 0 := by
  have eq (j : J) : b.degree = a.degree + eps j ↔
      affineLabel b = affineLabel a + step j := by
    constructor
    · intro h
      refine tail_eq (by simp [sum_add_distrib,affine_sum,sum_step]) ?_
      intro i
      simp only [Pi.add_apply,affine_succ,step_succ,h]
    · intro h
      ext i
      simpa only [Pi.add_apply,affine_succ,step_succ] using congrFun h i.succ
  apply Nat.cast_injective (R := ℂ)
  simp only [mult_cast,vector_verlinde,eq,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero,Nat.cast_one]

theorem generating : Generating (V) := by
  intro P h hs
  refine column_induction (fun _ => rfl) h ?_
  intro a b j hj
  apply hs
  rw [mult_ne,vector_verlinde]
  have e : b.degree = a.degree + eps (Fin.castSucc (n := n) j) := by
    rw [hj]
    congr 1
    ext i
    simp only [columnStep, eps, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  rw [ite_eq_left ⟨_,e⟩]
  exact one_ne_zero

end CatLib.WZW.TypeA
