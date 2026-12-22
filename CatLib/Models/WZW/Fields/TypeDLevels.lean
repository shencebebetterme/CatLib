/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:54:42 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDLow
public import CatLib.Models.WZW.Fields.Summand
public import CatLib.Modular.WZW.TypeDInduction
public import CatLib.Modular.WZW.TypeDSummand

/-! # The low-level type D fields -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false
local notation "P" => spin hn hk true

variable [Fintype (SimpleClass (W (.D n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ


theorem field_bound (K F : IntermediateField ℚ ℂ)
    (hx : Bounds K F (X)) (hp : Bounds K F (P)) :
    (B).globalFPField ≤ K ∧ (B).simpleFPField ≤ F := by
  apply Bounds.fields
  refine vector_induction hn hk ?_ (by simp [Bounds]) ?_
  · intro a b j e ha
    apply Bounds.summand K F _ hx ha
    rw [vector_verlinde hn hk,ite_eq_left ⟨j,e⟩]
  intro s
  cases s
  · have eq : (spin hn hk false).qdim = (P).qdim := spin_dimension hn hk false
    unfold Bounds
    rw [eq]
    exact hp
  exact hp

theorem level_one [Fintype (SimpleClass (W (.D n hn) 1))] :
    (fusionBasedRingData (C := W (T) 1) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W (T) 1) ℂ).simpleFPField = ⊥ := by
  have h := field_bound hn (k := 1) le_rfl ⊥ ⊥ (by simp [Bounds,vector_one])
    (by simp [Bounds,spin_one])
  exact ⟨bot_unique h.1,bot_unique h.2⟩

theorem level_two [Fintype (SimpleClass (W (.D n hn) 2))] :
    (fusionBasedRingData (C := W (T) 2) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W (T) 2) ℂ).simpleFPField = ℚ⟮(√(n : ℝ) : ℂ)⟯ := by
  have h := field_bound hn (k := 2) (by decide) ⊥ ℚ⟮(√(n : ℝ) : ℂ)⟯
    (by norm_num [Bounds,vector_two]) (by
      unfold Bounds
      rw [spin_two,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
      exact ⟨by simp,mem_adjoin_simple_self ℚ _⟩)
  refine ⟨bot_unique h.1,le_antisymm h.2 (adjoin_simple_le_iff.mpr ?_)⟩
  rw [← spin_two hn true]
  exact (simple_le_iff _).mp le_rfl _

end CatLib.WZW.TypeD
