/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:33:10 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Path
public import CatLib.Models.WZW.Fields.TypeDSector
public import CatLib.Models.WZW.Fields.TypeDLow

/-! # The vector fusion chain of type D at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD.LevelTwo
open CategoryTheory DynkinType Corner Metaplectic Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2000000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "L" => Weight (T) 2
local notation "O" => Weight.vacuum (T) 2
local notation "V" => vector hn (k := 2) (by decide)
local notation "R" => vector hn (k := 1) le_rfl
local notation "J" => along (R) 2
local notation "G" => exterior hn (k := 2) le_rfl
local notation "m₀" => (n-1)
local notation "N" => (2*n)
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "χ" => characterBasis (T) 2
local notation "U" => fun r => along (spin hn (k := 1) le_rfl r) 2

theorem first : (G) 1 = V := by
  apply Subtype.ext
  ext (i : Fin n)
  simp only [exterior,exteriorLabel,rank,vector,Pi.single_apply,Fin.ext_iff]
  split_ifs <;> omega

theorem distinct (i j : ℕ) (p : 1 ≤ i) (q : i < j) (r : j ≤ m₀) :
    (G) i ≠ (G) j := by
  intro e
  let l : Fin n := ⟨i-1,by omega⟩
  have h := congrFun (congrArg Subtype.val e) l
  simp only [exterior,exteriorLabel,rank,l] at h
  split_ifs at h <;> omega

theorem left_distinct : (O) ≠ J := by
  intro e
  have h := congrFun (congrArg Subtype.val e) (i₀)
  simp [Weight.vacuum,along,vector] at h

theorem left_apart (i : ℕ) (p : 1 ≤ i) (q : i ≤ m₀) :
    (G) i ∉ ({O,J} : Finset (L)) := by
  let l : Fin n := ⟨i-1,by omega⟩
  simp only [mem_insert,mem_singleton]
  rintro (e|e) <;> have h := congrFun (congrArg Subtype.val e) l <;>
    simp only [exterior,exteriorLabel,rank,l,Weight.vacuum,along,
      vector,Pi.single_apply,Fin.ext_iff] at h <;> split_ifs at h <;> omega

theorem start_hits : Hits (V) ((G) 1) {O,J} := by
  rw [first]
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · rw [mult_reciprocity,vector_charge,mult_comm,mult_vacuum]
    simp
  apply shift_mult hn _ _ _ (true,i₀)
  ext (i : Fin n)
  simp [Weight.degree,along,vector,Pi.single_apply,step,eps,Fin.ext_iff,rank]
  split_ifs <;> omega

theorem step_hits (i : ℕ) (_p : 1 ≤ i) (q : i < m₀) :
    mult (V) ((G) i) ((G) (i+1)) ≠ 0 := by
  apply shift_mult hn _ _ _ (true,⟨i,by omega⟩)
  ext (l : Fin n)
  simp only [Weight.degree,exterior,exteriorLabel,rank,Pi.add_apply,step,ite_true,eps,Fin.ext_iff]
  split_ifs <;> omega

theorem right_distinct : (U) true ≠ (U) false := by
  intro e
  have h := congrFun (congrArg Subtype.val e) (spinNode hn true)
  have ne : spinNode hn true ≠ spinNode hn false := by simp [spinNode,Fin.ext_iff]; omega
  simp [along,spin,ne] at h

theorem right_apart (i : ℕ) (p : 1 ≤ i) (q : i ≤ m₀) :
    (G) i ∉ ({(U) true,(U) false} : Finset (L)) := by
  let l : Fin n := ⟨i-1,by omega⟩
  simp only [mem_insert,mem_singleton]
  rintro (e|e) <;> have h := congrFun (congrArg Subtype.val e) l <;>
    simp [exterior,exteriorLabel,rank,l,along,spin,spinNode,Pi.single_apply,Fin.ext_iff] at h <;>
    split_ifs at h <;> omega

theorem end_hits : Hits (V) ((G) (n-1)) {(U) true,(U) false} := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · apply shift_mult hn _ _ _ (true,spinNode hn true)
    ext (i : Fin n)
    simp [Weight.degree,exterior,exteriorLabel,rank,along,spin,spinNode,Pi.single_apply,
      step,eps,Fin.ext_iff]
    split_ifs <;> omega
  apply shift_mult hn _ _ _ (false,spinNode hn true)
  ext (i : Fin n)
  simp [Weight.degree,exterior,exteriorLabel,rank,along,spin,spinNode,Pi.single_apply,
    step,eps,Fin.ext_iff]
  split_ifs <;> omega

def chain : Chain (V) (G) (m₀) :=
  path _ _ _ {O,J} {(U) true,(U) false} (by omega) (first hn) (vector_two hn)
    (distinct hn) (by simp [mass,left_distinct hn,Corner.qdim (vector_integral hn)]; norm_num)
    (Or.inr (by simp [mass,right_distinct hn,Corner.qdim (spin_integral hn true),
      Corner.qdim (spin_integral hn false)]; norm_num))
    (left_apart hn 2 (by decide) (by omega))
    (right_apart hn _ (by omega) (by omega))
    (start_hits hn) (end_hits hn) (step_hits hn) (vector_charge hn _)

theorem gamma_dim (i : ℕ) (p : 1 ≤ i) (q : i ≤ m₀) : ((G) i).qdim = 2 :=
  (chain hn).dimension i p q

end CatLib.WZW.TypeD.LevelTwo
