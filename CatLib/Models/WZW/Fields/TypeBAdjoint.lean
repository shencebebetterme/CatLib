/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:22:01 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeBVectorSquare
public import CatLib.Models.WZW.Fields.DimensionSupport

/-! # Adjoint generation and individual dimension fields in type B -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Corner
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "L" => Weight (T) k
local notation "V" => vector hn hk
local notation "R" => vector hn (k := 1) le_rfl
local notation "O" => Weight.vacuum (T) k
local notation "J" => Bool × Fin n
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
open DoubleRow Finset
local notation "Alt" => exterior hn (k := k) (by omega) 2

theorem constituent (u : k ≠ 2) (x : L) (ne : x ≠ O) (m : mult x (V) (V) ≠ 0) :
    ∃ l : 3 ≤ k, x = symmetricSquare hn l ∨ x = exterior hn (k := k) (Nat.le_trans (by decide : 2 ≤ 3) l) 2 := by
  rw [← mult_diagonal,vector_charge,mult_ne,vector_verlinde_all] at m
  have p : (V).val (spinNode hn) = 0 := by
    simp [vector,spinNode,Fin.ext_iff,show n-1 ≠ 0 by omega]
  simp only [p,ne_eq,not_true_eq_false,and_false,ite_false,add_zero] at m
  obtain ⟨⟨s,j⟩,e⟩ : ∃ r : J, x.degree = (V).degree + step r := by
    by_contra h
    exact m (ite_eq_right h)
  rw [vector_degree hn hk (i₀) rfl] at e
  cases s with
  | false =>
    by_cases z : j.val = 0
    · apply (ne _).elim
      apply Weight.degree_injective
      rw [e,show j = i₀ by exact Fin.ext z]
      simp [step,show (O).degree = 0 by ext i; simp [Weight.degree,Weight.vacuum]]
    have r := congrFun e j
    simp [Weight.degree,step,eps,Fin.ext_iff,rank] at r
    split_ifs at r <;> omega
  | true =>
    have le : j.val ≤ 1 := by
      by_contra! w
      let i : Fin n := ⟨j.val-1,by omega⟩
      have r := congrFun e i
      simp [Weight.degree,step,eps,Fin.ext_iff,i,rank] at r
      split_ifs at r <;> omega
    have l : 3 ≤ k := by
      have b : (T).signedLevel x.degree = (T).level x.val := signedLevel_cast _ _
      rw [e,map_add] at b
      simp [step,eps_level hn,le] at b
      have := x.property
      omega
    refine ⟨l,?_⟩
    rcases Nat.eq_zero_or_pos j.val with z|z
    · left
      exact Weight.degree_injective (e.trans (by
        rw [symmetric_degree hn l,show j = i₀ by exact Fin.ext z]; rfl))
    right
    exact Weight.degree_injective (e.trans (by
      rw [exterior_degree_two hn l,show j = i₁ by exact Fin.ext (by simp; omega),add_comm]; rfl))

include hk in
theorem spin_support (x : L) (p : x.val (spinNode hn) ≠ 0) (S : L → Prop)
    (s : FusionClosed S) (m : S x) : ∀ b, Diagonal S b := by
  have f : S (V) := s.diagonal m _ (by
    rw [mult_ne,vector_verlinde_self,ite_eq_left p]; exact one_ne_zero)
  intro b z r
  exact (vector_sector hn hk).reach _ s.vacuum (fun _ _ l => s.mul l f) z
    (neutral (vector_integral hn) r)

include hk in
theorem adjoint (u : k ≠ 2) {a : L} (h : a.qdim ≠ 1) (S : L → Prop)
    (s : FusionClosed S) (m : S a) : ∀ b, Diagonal S b := by
  have ne : a ≠ O := fun e => h (by rw [e]; simp)
  by_cases zero : a.val (spinNode hn) = 0
  case neg => exact spin_support hn hk a zero S s m
  obtain ⟨x,nx,v,w⟩ := branch hn hk a ne (Or.inr h) zero
  have mx := s.diagonal m _ w
  obtain ⟨h₃,hx⟩ := constituent hn hk u x nx v
  by_cases r : x.val (spinNode hn) = 0
  case neg => exact spin_support hn hk x r S s mx
  have b : (T).level x.val ≤ 2 := by
    rcases hx with rfl|rfl
    · simp [symmetricSquare,level,Pi.single_apply,comark]
    exact exterior_level hn 2
  have q : clear hn x := by
    intro i hi
    rw [show i = spinNode hn by exact Fin.ext (by simp [spinNode]; omega)]
    exact r
  obtain ⟨y,ny,vy,wy⟩ := branch hn hk x nx (Or.inl (by omega)) r
  have t := compare_square hn h₃ x b q
  obtain ⟨_,hy⟩ := constituent hn hk u y ny vy
  have both : mult (symmetricSquare hn h₃) x x ≠ 0 ∧ mult (Alt) x x ≠ 0 := by
    rcases hy with rfl|rfl
    · exact ⟨wy,t ▸ wy⟩
    exact ⟨t.symm ▸ wy,wy⟩
  apply all_diagonal hn hk (by omega) s
  intro z p
  by_cases e : z = O
  · exact e.symm ▸ s.vacuum
  obtain ⟨_,r⟩ := constituent hn hk u z e p
  exact s.diagonal mx z (by rcases r with rfl|rfl; exact both.1; exact both.2)

local notation "Data" => fusionBasedRingData (C := W (T) k) ℂ

include hk in
theorem label_trichotomy [Fintype (SimpleClass (W (B n hn) k))] (a : L) :
    a.labelField = ⊥ ∨ a.labelField = (Data).globalFPField ∨ a.labelField = (Data).simpleFPField := by
  by_cases u : k = 2
  · subst k
    exact (a.labelField_of_rational hk (level_two hn).1).imp_right Or.inr
  exact a.label_trichotomy hk (adjoint hn hk u)

end CatLib.WZW.TypeB
