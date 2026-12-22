/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:19:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDNegativeDouble

/-! # Comparing the orthogonal vector square constituents in type D -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Corner
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "L" => Weight (T) k
local notation "V" => vector hn hk
local notation "R" => vector hn (k := 1) le_rfl
local notation "O" => Weight.vacuum (T) k
local notation "J" => Bool × Fin n
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
open DoubleRow Finset
variable (h₃ : 3 ≤ k)

def symmetricSquare : Weight (T) k :=
  ⟨Pi.single (i₀) 2,by
    simp [level,comark,Pi.single_apply]
    omega⟩

local notation "Alt" => exterior hn (k := k) (by omega) 2
local notation "Sym" => symmetricSquare (hn := hn) h₃

theorem symmetric_degree : (Sym).degree = eps (i₀) + eps (i₀) := by
  ext (i : Fin n)
  simp [symmetricSquare,Weight.degree,Pi.single_apply,eps,Fin.ext_iff]
  split_ifs <;> omega

include h₃ in
theorem exterior_degree_two : (Alt).degree = eps (i₁) + eps (i₀) := by
  ext (i : Fin n)
  simp [exterior,exteriorLabel,Weight.degree,eps,Fin.ext_iff,rank]
  split_ifs <;> omega

theorem symmetric_ne : (Sym) ≠ O := by
  intro e
  have u := congrFun (congrArg Subtype.val e) (i₀)
  simp [symmetricSquare,Weight.vacuum] at u

include h₃ in
theorem exterior_ne : (Alt) ≠ O := by
  intro e
  have u := congrFun (congrArg Subtype.val e) (i₁)
  simp [exterior,exteriorLabel,Weight.vacuum] at u
  split_ifs at u

local notation "F" => ShortOrbit.series (t := T) k (fun i : J => step i + step i)
local notation "C₀" => characterBasis (T) k

include h₃ in
theorem double_series (a c : L) (b : (T).level a.val ≤ 2)
    (h : a = O ∨ a = c) (q : clear hn a) :
    (C₀).repr ((F) * (C₀) a) c =
      (if (Sym).degree + a.degree = c.degree then 1 else 0) -
      (if (Alt).degree + a.degree = c.degree then 1 else 0) +
      1 * (if a = c then 1 else 0) := by
  rw [DoubleRow.series a c step (step_permutation hn),Fintype.sum_prod_type,
    Fintype.sum_bool,symmetric_degree hn h₃,exterior_degree_two hn h₃]
  have z (j : Fin n) : j.val = 0 ↔ j = i₀ := by simp [Fin.ext_iff]
  have o (j : Fin n) : j.val = 1 ↔ j = i₁ := by simp [Fin.ext_iff]
  have r (j : Fin n) : j.val+2 = n ↔ j = spinNode hn false := by
    simp [spinNode,Fin.ext_iff]
    omega
  simp only [step,ite_true,Bool.false_eq_true,ite_false,positive_double hn h₃ a c b h,
    negative_double hn h₃ a c b h q,z,o,r,sum_sub_distrib]
  simp

include h₃ in
theorem compare_square (a : L) (b : (T).level a.val ≤ 2)
    (q : clear hn a) : mult (Sym) a a = mult (Alt) a a := by
  refine DoubleRow.compare _ _ _ (F) 1 ?_ ?_
  · intro c
    rw [double_series hn h₃ _ c (by simp [Weight.vacuum,level]) (Or.inl rfl)
      (fun _ _ => rfl),show (O).degree = 0 by ext i; simp [Weight.degree,Weight.vacuum]]
    simp only [add_zero,Weight.degree_injective.eq_iff]
  rw [double_series hn h₃ a a b (Or.inr rfl) q]
  have u (x : L) (p : x ≠ O) : x.degree + a.degree ≠ a.degree := by
    intro e
    apply p
    apply Weight.degree_injective
    rw [add_eq_right.mp e]
    ext i
    simp [Weight.degree,Weight.vacuum]
  simp [u _ (symmetric_ne hn h₃),u _ (exterior_ne hn h₃)]

end CatLib.WZW.TypeD
