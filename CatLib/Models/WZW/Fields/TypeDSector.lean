/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:03:37 +08:00
-/
module

public import CatLib.Models.WZW.Fields.VectorSector

/-! # Vector-sector generation and spin parity in type D -/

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

theorem vector_integral : Integral (R) := by
  change ∀ i, ((T).rootPairing ℝ).root' ((T).simpleIndex ℝ i) ((T).dynkinCoordinates.symm (R).degree) ∈ Set.range (Int.cast : ℤ → ℝ)
  rw [vector_degree hn _ (i₀) rfl]
  exact coweight hn _

theorem phase_vector (a : L) : value (R) a = (-1:ℂ) ^ (a.val (spinNode hn true) + a.val (spinNode hn false)) := by
  unfold value
  change (T).centralPhase ((T).dynkinCoordinates.symm (R).degree) a.degree = _
  rw [vector_degree hn _ (i₀) rfl]
  exact centralPhase_vector hn a.val

theorem phase_spin (r : Bool) : value (R) (spin hn hk r) = -1 := by
  rw [phase_vector]
  have ne : spinNode hn true ≠ spinNode hn false := by
    simp [spinNode,Fin.ext_iff]
    omega
  cases r <;> simp [spin,ne,Ne.symm ne]

theorem phase_self : value (R) (V) = 1 := by
  rw [phase_vector]
  simp [vector,spinNode,Fin.ext_iff,
    show n-1 ≠ 0 by omega,show n-2 ≠ 0 by omega]

theorem shift_mult (a b : L) (j : J) (e : b.degree = a.degree + step j) :
    mult (V) a b ≠ 0 := by
  rw [mult_ne,vector_verlinde,ite_eq_left ⟨j,e⟩]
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
    · intro r u
      rw [phase_spin] at u
      norm_num at u

theorem spin_integral (r : Bool) : Integral (spin hn (k := 1) le_rfl r) :=
  coweight hn _

theorem all_diagonal {S : L → Prop} (s : FusionClosed S)
    (d : Diagonal S (V)) : ∀ b, Diagonal S b := by
  apply (vector_sector hn hk).with_sign (spin_integral hn true) _ (vector_charge hn hk) s d
  rw [symmetric]
  exact phase_spin hn (k := 1) le_rfl true

end CatLib.WZW.TypeD
