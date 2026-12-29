/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:48:23 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.SlotVertex

/-! # A canonical basis for each trivalent fusion space

Each allowed slot gives one inclusion of the output line and a dual
projection. Together these inclusions form a basis, also for an empty channel.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels

variable {I : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  (N : Rules I M) (k : Type z) [Field k]
local notation "L" => GradedVec.line k

theorem slot_proj (a b c : I) (i j : N.Slot a b c) :
    N.slotVertex k a b c i ≫ N.slotProjection k a b c j = if i = j then 𝟙 _ else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact N.slotVertex_projection k a b c i i.property
  · have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
    apply from_line_ext
    simp [slotProjection,i.property,h,ne]

theorem slot_independent (a b c : I) :
    LinearIndependent k (fun i : N.Slot a b c => N.slotVertex k a b c i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g eq j
  have h := congrArg (fun f => f ≫ N.slotProjection k a b c j) eq
  simp only [Preadditive.sum_comp,Linear.smul_comp,slot_proj,Limits.zero_comp] at h
  rw [Finset.sum_eq_single j] at h
  · rw [ite_eq_left rfl] at h
    exact (smul_eq_zero.mp h).resolve_right (id_nonzero _)
  · intro i _ hi; simp [hi]
  · simp

def slotBasis (a b c : I) :
    Module.Basis (N.Slot a b c) k (L c ⟶ N.tensor (L a) (L b)) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (N.slot_independent k a b c)
    (N.line_multiplicity a b c).symm

@[simp] theorem slotBasis_apply (a b c : I) (i : N.Slot a b c) :
    N.slotBasis k a b c i = N.slotVertex k a b c i := by
  rw [slotBasis,coe_basisOfLinearIndependentOfCardEqFinrank']

end CatLib.FusionMultiplicity.Rules
