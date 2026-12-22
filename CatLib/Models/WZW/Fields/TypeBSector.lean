/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:03:37 +08:00
-/
module

public import CatLib.Models.WZW.Fields.VectorSector

/-! # Vector-sector generation and spin parity in type B -/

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

theorem vector_integral : Integral (R) := by
  change ∀ i, ((T).rootPairing ℝ).root' ((T).simpleIndex ℝ i) ((T).dynkinCoordinates.symm (R).degree) ∈ Set.range (Int.cast : ℤ → ℝ)
  rw [vector_degree hn _ (i₀) rfl]
  exact coweight hn

theorem phase_vector (a : L) : value (R) a = (-1:ℂ) ^ a.val (spinNode hn) := by
  unfold value
  change (T).centralPhase ((T).dynkinCoordinates.symm (R).degree) a.degree = _
  rw [vector_degree hn _ (i₀) rfl]
  exact centralPhase_vector hn a.val

theorem phase_spin : value (R) (spin hn hk) = -1 := by
  rw [phase_vector]
  simp [spin]

theorem phase_self : value (R) (V) = 1 := by
  rw [phase_vector]
  simp [vector,spinNode,Fin.ext_iff,
    show n-1 ≠ 0 by omega]

theorem shift_mult (a b : L) (j : J) (e : b.degree = a.degree + step j) :
    mult (V) a b ≠ 0 := by
  have p : b ≠ a := by
    intro u
    rw [u] at e
    exact step_ne_zero j (left_eq_add.mp e)
  rw [mult_ne,vector_verlinde hn hk a b p,ite_eq_left ⟨j,e⟩]
  exact one_ne_zero

theorem vector_charge : (T).charge k (V) = V := by
  have e : (O).degree = (V).degree + step (false,i₀) := by
    rw [vector_degree hn hk (i₀) rfl]
    change (O).degree = eps (i₀) + -eps (i₀)
    rw [add_neg_cancel]
    ext i
    simp [Weight.degree,Weight.vacuum]
  have h := shift_mult hn hk _ _ _ e
  rw [mult_ne,verlinde_unit] at h
  split at h <;> tauto

theorem vector_sector : VectorSector (V) (R) where
  integral := vector_integral hn
  reach P h hs := by
    intro x
    refine vector_induction hn hk (P := fun a => value (R) a = 1 → P a) ?_ ?_ ?_ x
    · intro a b j e p u
      have r := shift_mult hn hk a b j e
      rw [selection (vector_integral hn) r,phase_self,one_mul] at u
      exact hs a b r (p u)
    · exact fun _ => h
    · intro u
      rw [phase_spin] at u
      norm_num at u

theorem all_diagonal (l : 2 ≤ k) {S : L → Prop} (s : FusionClosed S)
    (d : Diagonal S (V)) : ∀ b, Diagonal S b := by
  let x := exterior hn l n
  have e : x.val (spinNode hn) = 2 := by
    simp [x,exterior,exteriorLabel,spinNode,show n-1+1 = n by omega]
  apply (vector_sector hn hk).with_loop x _ _ s d
  · rw [phase_vector,e]; norm_num
  · rw [mult_ne,vector_verlinde_self,e,ite_eq_left (by decide)]
    exact one_ne_zero

end CatLib.WZW.TypeB
