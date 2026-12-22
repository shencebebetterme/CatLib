/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:00:05 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionSupport
public import CatLib.Models.WZW.Fields.LabelField

/-! # Detecting global dimension fields from adjoint constituents -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open SlTwo (realField)
variable {t : DynkinType} {k : ℕ}
local notation "O" => Weight.vacuum t k
local notation "D" => t.charge k
local notation "N" => t.verlinde k

open MonoidalCategory in
theorem dimension_closed (K : IntermediateField ℚ ℂ) :
    FusionClosed (fun a : Weight t k => (a.qdim : ℂ) ∈ K) where
  vacuum := by simp
  dual := by simp
  mul := by
    intro a b c p ha hb
    let := SimpleClass.fintype ℂ (W t k)
    let M := quantumModel t k
    let A := dimensionSubcategory (C := W t k) ℂ K
    have m : A.property (M.line a ⊗ M.line b) := by
      unfold A
      rw [dimensionSubcategory_iff,fusionFPDim_tensor,
        ← fusionFPDim_iso ℂ (M.repIso a),← fusionFPDim_iso ℂ (M.repIso b),
        quantumModel_fpDim,quantumModel_fpDim,Complex.ofReal_mul]
      exact K.mul_mem ha hb
    unfold mult at p
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero p)
    let : Simple (M.line c) := Simple.of_iso (M.repIso c).symm
    let := mono_of_nonzero_from_simple hf
    have l := (dimensionSubcategory_iff ℂ K _).mp (A.property.prop_of_mono f m)
    rw [← fusionFPDim_iso ℂ (M.repIso c),quantumModel_fpDim] at l
    exact l

theorem square_of_diagonal {K : IntermediateField ℚ ℂ} (a : Weight t k)
    (h : Diagonal (fun b => (b.qdim : ℂ) ∈ K) a) :
    (a.qdim : ℂ)^2 ∈ K := by
  have e := t.verlinde_qdim k (D a) a
  rw [qdim_charge,← sq] at e
  rw [← e]
  apply K.sum_mem
  intro z _
  rw [← mult_cast]
  by_cases zero : mult (D a) a z = 0
  · simp [zero]
  exact K.mul_mem (K.natCast_mem _) (h z (by rwa [← mult_diagonal]))

local notation "BData" => fusionBasedRingData (C := W t k) ℂ
variable [Fintype (SimpleClass (W t k))]

/-- An individual label field is either rational, global, or the whole simple
dimension field whenever every nonpointed closed subset contains the adjoint. -/
theorem Weight.label_trichotomy (hk : 1 ≤ k) (a : Weight t k)
    (h : a.qdim ≠ 1 → ∀ S : Weight t k → Prop, FusionClosed S → S a → ∀ b, Diagonal S b) :
    a.labelField = ⊥ ∨ a.labelField = (BData).globalFPField ∨
    a.labelField = (BData).simpleFPField := by
  by_cases p : a.qdim = 1
  · left
    exact bot_unique (adjoin_simple_le_iff.mpr (by simp [p]))
  right
  apply a.labelField_eq hk
  apply (global_le_iff _).mpr
  exact fun b => square_of_diagonal b (h p _ (dimension_closed a.labelField)
    (mem_adjoin_simple_self ℚ _) b)

end CatLib.WZW
