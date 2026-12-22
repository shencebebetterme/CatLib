/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:52:00 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE7Graph
public import CatLib.Models.WZW.Fields.TypeE7Roots
public import CatLib.Models.WZW.Fields.DimensionSupport

/-! # The adjoint subcategory and individual label fields in E₇ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType AlcoveGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => E₇
local notation "L" => Weight (T) k
local notation "O" => Weight.vacuum (T) k
local notation "V" => vector hk
local notation "J" => Bool × Fin 28
local notation "D" => step
variable (h : 2 ≤ k)
open AdjointOrbit

def theta : L := ⟨![1,0,0,0,0,0,0],by rw [level_eq]; simpa using h⟩
local notation "A" => theta h

theorem theta_degree : (A).degree = ![1,0,0,0,0,0,0] := by
  ext i
  change Fin 7 at i
  fin_cases i <;> rfl

def second : L := ⟨![0,0,0,0,0,1,0],by rw [level_eq]; simpa using h⟩
local notation "Y" => second h

theorem second_degree : (Y).degree = ![0,0,0,0,0,1,0] := by
  ext i
  change Fin 7 at i
  fin_cases i <;> rfl

def doubleVector : L := ⟨![0,0,0,0,0,0,2],by rw [level_eq]; simpa using h⟩
local notation "Z" => doubleVector h

theorem doubleVector_degree : (Z).degree = ![0,0,0,0,0,0,2] := by
  ext i
  change Fin 7 at i
  fin_cases i <;> rfl

theorem theta_eq : (A).degree = fun i => ((T).adjointLabel i : ℤ) := by
  rw [theta_degree,adjointLabel_E₇]
  decide +kernel

theorem theta_ne : (A) ≠ O := by
  intro e
  have p := congrArg Weight.degree e
  rw [theta_degree,show (O).degree = 0 by ext i; simp [Weight.degree,Weight.vacuum]] at p
  exact (by decide +kernel : (![1,0,0,0,0,0,0] : Fin 7 → ℤ) ≠ 0) p

theorem neighbors (x : L) (m : mult x (V) (V) ≠ 0) (p : x ≠ O) :
    ∃ l : 2 ≤ k, x = theta l ∨ x = second l ∨ x = doubleVector l := by
  rw [mult_comm,mult_ne,vector_verlinde] at m
  split at m
  · rename_i e
    obtain ⟨j,f⟩ := e
    have q : (V).degree = ![0,0,0,0,0,0,1] := by rw [vector_degree]; decide +kernel
    rw [q] at f
    have g := (sub_eq_iff_eq_add.mpr f).symm
    have choices : ∀ j : J, let z := (![0,0,0,0,0,0,1] : Fin 7 → ℤ) - (D) j;
        (∀ i, 0 ≤ z i) → z = 0 ∨ z = ![1,0,0,0,0,0,0] ∨ z = ![0,0,0,0,0,1,0] ∨ z = ![0,0,0,0,0,0,2] := by decide +kernel
    have r := choices j
    dsimp only at r
    rw [← g] at r
    have u := r (fun i => Int.natCast_nonneg _)
    have l : 2 ≤ k := by
      have z : (T).signedLevel x.degree = 2 := by
        rcases u with b|b|b|b
        · exact (p (Weight.degree_injective (b.trans
            (by ext i; simp [Weight.degree,Weight.vacuum])))).elim
        all_goals rw [b]; decide +kernel
      have z' : (T).signedLevel x.degree = (T).level x.val := (T).signedLevel_cast _
      have := x.property
      omega
    refine ⟨l,?_⟩
    simp only [← Weight.degree_injective.eq_iff,theta_degree,second_degree,doubleVector_degree]
    exact u.resolve_left (fun b => p (Weight.degree_injective (b.trans
      (by ext i; simp [Weight.degree,Weight.vacuum]))))
  contradiction

include hk in
theorem from_theta {S : L → Prop} (s : FusionClosed S) (p : S (A)) : Diagonal S (V) := by
  have exp := root_system.expansion (theta_eq h)
  have y : S (Y) := by
    have ne : (Y) ≠ (A) := by
      rw [Ne,← Weight.degree_injective.eq_iff,second_degree,theta_degree]; decide +kernel
    refine s.mul (exp.shift (theta_ne h) ne 14 ?_) p p
    rw [second_degree,theta_degree]
    decide +kernel
  have z : S (Z) := by
    have ne : (Z) ≠ (Y) := by
      rw [Ne,← Weight.degree_injective.eq_iff,doubleVector_degree,second_degree]; decide +kernel
    refine s.mul (exp.shift (theta_ne h) ne 56 ?_) p y
    rw [doubleVector_degree,second_degree]
    decide +kernel
  intro b m
  by_cases q : b = O
  · exact q.symm ▸ s.vacuum
  obtain ⟨_,rfl|rfl|rfl⟩ := neighbors hk b m q
  · exact p
  · exact y
  · exact z

include hk in
theorem adjoint (except : k ≠ 2) {a : L} (q : a.qdim ≠ 1) (S : L → Prop) (s : FusionClosed S) (p : S a) :
    ∀ b, Diagonal S b := by
  obtain ⟨x,n,m,r⟩ := AlcoveGraph.branch (moves hk) a q
  have z := s.diagonal p x r
  obtain ⟨l,f⟩ := neighbors hk x m n
  apply (generating hk).diagonal s
  apply from_theta hk l s
  rcases f with rfl|rfl|rfl
  · exact z
  · apply s.diagonal z
    exact root_system.diagonal (theta_eq l) (theta_ne l) hk _ false
      (by rw [level_eq]; simp [second,Ne.symm except])
      (by rw [wall_counts.1]; exact wall_counts.2.1.trans_ne (by decide))
  · apply s.diagonal z
    exact root_system.diagonal (theta_eq l) (theta_ne l) hk _ false
      (by rw [level_eq]; simp [doubleVector,Ne.symm except])
      (by rw [wall_counts.1]; exact wall_counts.2.2.trans_ne (by decide))

local notation "B" => fusionBasedRingData (C := W (T) k) ℂ
open scoped Classical
set_option synthInstance.maxHeartbeats 160000

include hk in
theorem label_trichotomy [Fintype (SimpleClass (W E₇ k))] (except : k ≠ 2) (a : L) :
    a.labelField = ⊥ ∨ a.labelField = (B).globalFPField ∨ a.labelField = (B).simpleFPField :=
  a.label_trichotomy hk (adjoint hk except)

end CatLib.WZW.TypeE7
