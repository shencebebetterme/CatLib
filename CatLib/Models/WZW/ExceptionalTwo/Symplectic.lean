/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:04:59 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalTwo.Phases
public import CatLib.Models.WZW.Fields.TypeCGraph

/-! # The symplectic level-one factor of E₇ at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC.Four
open CategoryTheory DynkinType Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "L" => Weight (C 2) 1
local notation "V" => exterior (n:=2) (k:=1) le_rfl le_rfl 1

def form : ScaledForm (.C 2) 2 where
  pos := by decide
  entry := ![![1,1],![1,2]]
  check := by decide +kernel

def weight : Fin 3 → L :=
  ![Weight.vacuum (.C 2) 1,⟨![0,1],by decide +kernel⟩,V]

def labels : Fin 3 ≃ L := Equiv.ofBijective weight (by
  constructor
  · exact (by decide +kernel : ∀ i j, weight i = weight j → i = j)
  intro a
  have h := a.property
  simp only [level,rank,comark,Fin.sum_univ_two,one_mul] at h
  have q : a.val 0 = 0 ∧ a.val 1 = 0 ∨ a.val 0 = 0 ∧ a.val 1 = 1 ∨
      a.val 0 = 1 ∧ a.val 1 = 0 := by omega
  rcases q with q|q|q
  · refine ⟨0,Subtype.ext ?_⟩
    funext i
    change Fin 2 at i
    fin_cases i <;> [exact q.1.symm; exact q.2.symm]
  · refine ⟨1,Subtype.ext ?_⟩
    funext i
    change Fin 2 at i
    fin_cases i <;> [exact q.1.symm; exact q.2.symm]
  · refine ⟨2,Subtype.ext ?_⟩
    funext i
    change Fin 2 at i
    fin_cases i <;> [exact q.1.symm; exact q.2.symm])

def edge (i j : Fin 3) : ℕ := if (i = 2 ↔ j = 2) then 0 else 1

theorem vector_rule (i j : Fin 3) : mult (V) (labels i) (labels j) = edge i j := by
  have cmp : ∀ i j, Edge le_rfl (weight i) (weight j) ↔ edge i j = 1 := by
    unfold Edge Adjacent
    decide +kernel
  rw [vector_mult]
  have h : Edge le_rfl (labels i) (labels j) ↔ edge i j = 1 := cmp i j
  simp only [h]
  unfold edge
  split <;> simp

theorem qdim (i : Fin 3) : (labels i).qdim = ![1,1,√2] i := by
  let d (j : Fin 3) := (labels j).qdim
  have eq (a : Fin 3) : (∑ b, (edge a b : ℝ) * d b) = d 2 * d a := by
    simp_rw [← vector_rule]
    unfold d
    rw [Equiv.sum_comp labels (fun b => (mult (V) (labels a) b : ℝ) * b.qdim),mult_qdim]
    rfl
  have a : d 0 = 1 := Weight.qdim_vacuum _ _
  have p : 0 < d 2 := (labels 2).qdim_pos
  have b : d 1 = 1 := by
    have u := eq 1
    norm_num [Fin.sum_univ_three,edge] at u
    exact mul_left_cancel₀ p.ne' (by simpa using u.symm)
  have c : d 2 = √2 := by
    have u := eq 2
    norm_num [Fin.sum_univ_three,edge,a,b] at u
    rw [u,Real.sqrt_mul_self p.le]
  fin_cases i
  · exact a
  · exact b
  · exact c

def expTable : Fin 3 → ℤ := ![0,8,5]

theorem twist (i : Fin 3) :
    (labels i).twist = Complex.exp (π * Complex.I * expTable i / 8) := by
  have a : ∀ i, form.exponent (weight i) = expTable i := by decide +kernel
  have h := form.casimir (labels i)
  rw [show form.exponent (labels i) = expTable i from a i] at h
  norm_num at h
  rw [Weight.twist,dualCoxeter_C,show (labels i).casimir = (expTable i : ℝ)/2 by linarith]
  push_cast
  ring_nf

end CatLib.WZW.TypeC.Four
