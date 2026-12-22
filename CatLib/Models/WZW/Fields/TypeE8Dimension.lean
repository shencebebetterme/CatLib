/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:59:01 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeGDimension
public import CatLib.Modular.WZW.TypeE8LevelTwoTwist
public import CatLib.Modular.WZW.TypeE8Fusion
public import CatLib.Modular.WZW.TypeE8Complete
public import CatLib.Models.WZW.Fields.Opposition

/-! # Generation by the adjoint dimension in type E₈ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "N" => E₈.shiftedLevel k
local notation "X" => adjoint hk
set_option maxRecDepth 6000

def form : ScaledForm E₈ 1 where
  pos := by decide
  entry := ![![4,5,7,10,8,6,4,2], ![5,8,10,15,12,9,6,3], ![7,10,14,20,16,12,8,4],
    ![10,15,20,30,24,18,12,6], ![8,12,16,24,20,15,10,5], ![6,9,12,18,15,12,8,4],
    ![4,6,8,12,10,8,6,3], ![2,3,4,6,5,4,3,2]]
  check := by decide +kernel

variable [Fintype (SimpleClass (W .E₈ k))]
local notation "F" => fusionBasedRingData (C := W E₈ k) ℂ

theorem adjoint_bounds {K L : IntermediateField ℚ ℂ} (h : Bounds K L (X)) :
    (F).globalFPField ≤ K ∧ (F).simpleFPField ≤ L := by
  apply Bounds.fields K L
  refine adjoint_induction ?_ (by simp [Bounds])
  intro a b j e ha
  by_cases ne : b = a
  · rwa [ne]
  apply Bounds.summand K L _ h ha
  rw [adjoint_verlinde hk _ _ ne,ite_eq_left ⟨j,e⟩]

theorem generates : (F).simpleFPField = ℚ⟮((X).qdim : ℂ)⟯ := by
  have m := mem_adjoin_simple_self ℚ ((X).qdim : ℂ)
  exact le_antisymm (adjoint_bounds hk (K := ℚ⟮((X).qdim : ℂ)⟯) ⟨pow_mem m 2,m⟩).2
    (adjoin_simple_le_iff.mpr ((simple_le_iff _).mp le_rfl _))

theorem global_eq (h : 3 ≤ k) : (F).globalFPField = (F).simpleFPField := by
  apply le_antisymm (F).globalFPField_le
  rw [generates (by omega)]
  refine adjoin_simple_le_iff.mpr (square_summand ?_)
  rw [adjoint_verlinde_self,adjoint_level,ite_eq_right (show 2 ≠ k by omega),adjoint_val]
  simp
  decide +kernel

omit [Fintype (SimpleClass (W .E₈ k))] in
theorem real_upper : eigenvalueField E₈ k ≤ SlTwo.realField (N) := by
  simpa only [one_mul] using form.real (k := k)
    (List.flatten (List.replicate 15 [0,1,2,3,4,5,6,7])) (by decide +kernel)

end CatLib.WZW.TypeE8
