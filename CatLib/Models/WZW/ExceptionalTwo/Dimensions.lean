/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:56:33 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE7Graph
public import CatLib.Models.WZW.Fields.TypeE7Two
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! # The six weights and minuscule graph of E₇ at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Two
open CategoryTheory DynkinType IntermediateField Finset Real
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "L" => Weight E₇ 2
local notation "V" => TypeE7.vector (k:=2) (by decide)

/-- In order, the vacuum, 2Λ₇, Λ₂, Λ₆, Λ₁ and Λ₇. -/
def weight : Fin 6 → L :=
  ![⟨![0,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,0,2],by decide +kernel⟩,
    ⟨![0,1,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,1,0],by decide +kernel⟩,
    ⟨![1,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,0,0,0,0,0,1],by decide +kernel⟩]

def labels : Fin 6 ≃ L := Equiv.ofBijective weight (by
  constructor
  · exact (by decide +kernel : ∀ i j, weight i = weight j → i = j)
  intro a
  rcases two_cases a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨4,rfl⟩)

theorem zero : labels 0 = Weight.vacuum E₇ 2 := by
  apply Subtype.ext
  funext i
  change Fin 7 at i
  fin_cases i <;> rfl

theorem five : labels 5 = V := by
  apply Subtype.ext
  funext i
  change Fin 7 at i
  fin_cases i <;> decide +kernel

def edge (i j : Fin 6) : ℕ :=
  if i = 5 ∧ j ∈ ({0,1,3,4} : Finset (Fin 6)) ∨ j = 5 ∧ i ∈ ({0,1,3,4} : Finset (Fin 6)) ∨
    i = 2 ∧ (j = 3 ∨ j = 4) ∨ j = 2 ∧ (i = 3 ∨ i = 4) then 1 else 0

theorem vector_rule (i j : Fin 6) : mult (V) (labels i) (labels j) = edge i j := by
  have cmp : ∀ i j, (∃ a, (weight j).degree = (weight i).degree + step a) ↔
      edge i j = 1 := by decide +kernel
  have bin : ∀ i j, edge i j = 0 ∨ edge i j = 1 := by decide +kernel
  rw [(moves (k:=2) (by decide)).mult_eq]
  have h : (∃ a, (labels j).degree = (labels i).degree + step a) ↔ edge i j = 1 := cmp i j
  simp only [h]
  rcases bin i j with h|h <;> simp [h]

def dims : Fin 6 → ℝ := ![1,1,√2,φ,φ,√2*φ]

theorem qdim (i : Fin 6) : (labels i).qdim = dims i := by
  let d (j : Fin 6) := (labels j).qdim
  have eq (a : Fin 6) : (∑ b, (edge a b : ℝ) * d b) = (√2*φ) * d a := by
    simp_rw [← vector_rule]
    unfold d
    rw [Equiv.sum_comp labels (fun b => (mult (V) (labels a) b : ℝ) * b.qdim),mult_qdim,
      vector_two,Real.goldenRatio,mul_div_assoc]
  have a : d 0 = 1 := by unfold d; rw [zero]; simp
  have f : d 5 = √2 * φ := by
    unfold d
    rw [five,vector_two,Real.goldenRatio,mul_div_assoc]
  have b : d 1 = 1 := by
    have u := eq 1
    norm_num [Fin.sum_univ_succ,edge,f] at u
    exact mul_left_cancel₀ (show √2*φ ≠ 0 by have := Real.goldenRatio_pos; positivity)
      (by simpa using u.symm)
  have t := eq 5
  have u := eq 2
  have y := eq 3
  have z := eq 4
  norm_num [Fin.sum_univ_succ,edge,a,b,f] at t u y z
  have h : (√2*φ)^2 = 2+2*φ := by
    rw [mul_pow,sq_sqrt (by norm_num),Real.goldenRatio_sq]; ring
  have nz : √2*φ ≠ 0 := by have := Real.goldenRatio_pos; positivity
  have c : d 2 = √2 := by
    apply mul_left_cancel₀ nz
    linear_combination t + h - u - φ * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have e : d 3 = d 4 := mul_left_cancel₀ nz (y.symm.trans z)
  have g : d 3 = φ := by linear_combination (t + h + e)/2
  change d i = _
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact g
  · exact e.symm.trans g
  · exact f

end CatLib.WZW.TypeE7.Two
