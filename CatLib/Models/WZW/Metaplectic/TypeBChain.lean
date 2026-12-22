/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:33:10 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Path
public import CatLib.Models.WZW.Fields.TypeBSector
public import CatLib.Models.WZW.Fields.TypeBLow

/-! # The vector fusion chain of type B at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB.LevelTwo
open CategoryTheory DynkinType Corner Metaplectic Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Weight (T) 2
local notation "O" => Weight.vacuum (T) 2
local notation "V" => vector hn (k := 2) (by decide)
local notation "R" => vector hn (k := 1) le_rfl
local notation "J" => along (R) 2
local notation "G" => exterior hn (k := 2) le_rfl
local notation "m₀" => (n)
local notation "N" => (2*n+1)
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "χ" => characterBasis (T) 2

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
  exact exterior_succ_degree hn le_rfl ⟨i,q⟩

theorem end_hits : Hits (V) ((G) n) {(G) n} := by
  intro x hx
  rw [mem_singleton.mp hx,mult_ne,vector_verlinde_self]
  simp [exterior,exteriorLabel,spinNode,show n-1+1 = n by omega]

def chain : Chain (V) (G) (m₀) :=
  path _ _ _ {O,J} {(G) n} (by omega) (first hn) (vector_two hn)
    (distinct hn) (by simp [mass,left_distinct hn,Corner.qdim (vector_integral hn)]; norm_num)
    (Or.inl rfl)
    (left_apart hn 2 (by decide) (by omega))
    (by simpa using distinct hn (n-1) n (by omega) (by omega) le_rfl)
    (start_hits hn) (end_hits hn) (step_hits hn) (vector_charge hn _)

theorem gamma_dim (i : ℕ) (p : 1 ≤ i) (q : i ≤ m₀) : ((G) i).qdim = 2 :=
  (chain hn).dimension i p q

end CatLib.WZW.TypeB.LevelTwo
