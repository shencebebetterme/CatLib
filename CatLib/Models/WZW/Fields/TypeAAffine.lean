/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:02:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionGraph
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

def affineLabel (a : L) : J → ℤ := Fin.cases ((k : ℤ) - ((T).level a.val : ℤ))
  (fun i => a.val i)

theorem affine_succ (a : L) (i : Fin n) : affineLabel hn a i.succ = a.degree i := by
  simp [affineLabel, Weight.degree]

theorem affine_nonneg (a : L) (i : J) : 0 ≤ affineLabel hn a i := by
  cases i using Fin.cases with
  | zero => simpa [affineLabel] using a.property
  | succ i => simp [affineLabel]

theorem affine_sum (a : L) : ∑ i, affineLabel hn a i = k := by
  rw [Fin.sum_univ_succ]
  simp [affineLabel,level,comark]

private theorem tail_eq {a b : J → ℤ} (s : ∑ i, a i = ∑ i, b i)
    (h : ∀ i : Fin n, a i.succ = b i.succ) : a = b := by
  have summation : ∑ i : Fin n, a i.succ = ∑ i : Fin n, b i.succ := sum_congr rfl fun i _ => h i
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,summation] at s
  ext i
  cases i using Fin.cases
  · omega
  · apply h

theorem affine_inj : Function.Injective (affineLabel hn (k := k)) := by
  intro a b h
  apply Weight.degree_injective
  ext i
  simpa only [affine_succ] using congrFun h i.succ

theorem affine_exists (a : J → ℤ) (p : ∀ i, 0 ≤ a i) (s : ∑ i, a i = k) :
    ∃ b : L, affineLabel hn b = a := by
  let b : Fin n → ℕ := fun i => (a i.succ).toNat
  have bound : (T).level b ≤ k := by
    rw [Fin.sum_univ_succ] at s
    apply Int.ofNat_le.mp
    simp only [level,comark,one_mul,Nat.cast_sum,b,Int.toNat_of_nonneg (p _)]
    exact le_trans (le_add_of_nonneg_left (p 0)) s.le
  refine ⟨⟨b,bound⟩,tail_eq ((affine_sum hn _).trans s.symm) ?_⟩
  intro i
  simp [affineLabel,b,Int.toNat_of_nonneg (p _)]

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
    mult (V) a b = if ∃ j : J, affineLabel hn b = affineLabel hn a + step j then 1 else 0 := by
  have eq (j : J) : b.degree = a.degree + eps j ↔
      affineLabel hn b = affineLabel hn a + step j := by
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
