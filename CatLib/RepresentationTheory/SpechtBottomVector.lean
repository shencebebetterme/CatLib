/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:31 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtBottomMap
public import CatLib.RepresentationTheory.SpechtOpposite

/-! # A vector detecting the first occurrence

Apply column alternation to the word listing the lower cells in tableau
order. Only permutations fixing the first row pointwise survive upon
restriction. This gives the column sum of the tail without a scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped Classical MonoidAlgebra
variable (k : Type) [Field k] {n : ℕ} (p : Nat.Partition n)
local notation "T" => tableau p
local notation "U" => tableau (tail p)
local notation "G" => Perm (Fin (depth p))
local notation "V" => Colors k n (depth p)
local notation "ρ" => colors k n (depth p)
local notation "B" => bottomMap p k

def bottomVector : V := Pi.single (bottom p) 1

theorem bottomVector_eq (c : (T).columns) (g : G) :
    bottomVector k p (c.val ∘ (bottom p ∘ (g⁻¹ : G))) =
      if g ∈ (U).columns ∧ c.val = up p g then 1 else 0 := by
  have e : c.val ∘ (bottom p ∘ (g⁻¹ : G)) = bottom p ↔
      g ∈ (U).columns ∧ c.val = up p g := by
    constructor
    · intro h
      apply col_unique p c g
      intro i
      simpa using congrFun h (g i)
    · rintro ⟨_,h⟩
      rw [h]
      funext i
      simp [up_bottom]
  simp only [bottomVector,Pi.single_apply,e]

theorem bottomVector_coeff (g : G) :
    ((B) ((ρ) ((T).columnSum k) (bottomVector k p))).coeff g =
      if g ∈ (U).columns then sign k g else 0 := by
  rw [bottomMap_coeff,← reverse_columnSum k (T),Tableau.columnSum]
  simp only [map_sum,map_smul,reverse_of,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,colors_apply,smul_eq_mul]
  change (∑ c : (T).columns, sign k c.val *
    bottomVector k p (c.val ∘ (bottom p ∘ (g⁻¹ : G)))) = _
  simp only [bottomVector_eq]
  by_cases hg : g ∈ (U).columns
  · let u : (T).columns := ⟨_,up_col p ⟨g,hg⟩⟩
    rw [Finset.sum_eq_single u]
    · have eq : u.val = up p g := rfl
      rw [ite_eq_left ⟨hg,eq⟩,mul_one,ite_eq_left hg,eq,sign,up,Perm.sign_extendDomain]
      rfl
    · intro c _ ne
      rw [ite_eq_right (fun h => ne (Subtype.ext h.2)),mul_zero]
    · simp
  · simp [hg]

theorem bottomVector_column :
    (B) ((ρ) ((T).columnSum k) (bottomVector k p)) = (U).columnSum k := by
  ext g
  rw [bottomVector_coeff,Tableau.columnSum]
  simp only [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  have eq (c : (U).columns) :
      (MonoidAlgebra.of k _ c.val).coeff g = if c.val = g then 1 else 0 :=
    Finsupp.single_apply
  simp only [eq]
  by_cases hg : g ∈ (U).columns
  · rw [Finset.sum_eq_single (⟨g,hg⟩ : (U).columns)]
    · simp [hg]
    · intro c _ ne
      rw [ite_eq_right (fun h => ne (Subtype.ext h)),mul_zero]
    · simp
  · rw [ite_eq_right hg]
    symm
    exact Finset.sum_eq_zero fun c _ => by
      rw [ite_eq_right (fun h : c.val = g => hg (h ▸ c.property)),mul_zero]

end CatLib.Specht
