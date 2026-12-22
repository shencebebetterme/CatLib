/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:01:02 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeBLow
public import CatLib.Models.WZW.Fields.Summand
public import CatLib.Modular.WZW.TypeBInduction
public import CatLib.Modular.WZW.TypeBFusion

/-! # The level one and two type B fields -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn
local notation "P" => spin hn hk

variable [Fintype (SimpleClass (W (.B n hn) k))]
local notation "F" => fusionBasedRingData (C := W (T) k) ℂ


theorem field_bound (K E : IntermediateField ℚ ℂ)
    (hx : Bounds K E (X)) (hp : Bounds K E (P)) :
    (F).globalFPField ≤ K ∧ (F).simpleFPField ≤ E := by
  apply Bounds.fields
  refine vector_induction hn hk ?_ (by simp [Bounds]) hp
  intro a b j e ha
  by_cases h : b = a
  · rwa [h]
  apply Bounds.summand K E _ hx ha
  rw [vector_verlinde hn hk _ _ h,ite_eq_left ⟨j,e⟩]

theorem level_one [Fintype (SimpleClass (W (.B n hn) 1))] :
    (fusionBasedRingData (C := W (T) 1) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W (T) 1) ℂ).simpleFPField = ℚ⟮(√2 : ℂ)⟯ := by
  have h := field_bound hn (k := 1) le_rfl ⊥ ℚ⟮(√2 : ℂ)⟯
    (by simp [Bounds,vector_one]) (by
      unfold Bounds
      rw [spin_one,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
      exact ⟨by norm_num,mem_adjoin_simple_self ℚ _⟩)
  refine ⟨bot_unique h.1,le_antisymm h.2 (adjoin_simple_le_iff.mpr ?_)⟩
  rw [← spin_one hn]
  exact (simple_le_iff _).mp le_rfl _

theorem level_two [Fintype (SimpleClass (W (.B n hn) 2))] :
    (fusionBasedRingData (C := W (T) 2) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W (T) 2) ℂ).simpleFPField = ℚ⟮(√(2*n+1 : ℝ) : ℂ)⟯ := by
  have h := field_bound hn (k := 2) (by decide) ⊥ ℚ⟮(√(2*n+1 : ℝ) : ℂ)⟯
    (by norm_num [Bounds,vector_two]) (by
      unfold Bounds
      rw [spin_two,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),← Nat.cast_two (R := ℝ),
        ← Nat.cast_mul,← Nat.cast_succ,Complex.ofReal_natCast]
      exact ⟨IntermediateField.natCast_mem _ _,mem_adjoin_simple_self ℚ _⟩)
  refine ⟨bot_unique h.1,le_antisymm h.2 (adjoin_simple_le_iff.mpr ?_)⟩
  rw [← spin_two hn]
  exact (simple_le_iff _).mp le_rfl _

end CatLib.WZW.TypeB
