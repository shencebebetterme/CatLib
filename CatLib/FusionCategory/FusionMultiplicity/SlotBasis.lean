/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:48:23 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Products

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

def slotVertex (a b c : I) (i : M) : L c ⟶ N.tensor (L a) (L b) :=
  (homFromLine c _).symm (N.pure _ _ a b c i (lineOne a) (lineOne b))

@[simp] theorem slotVertex_generator (a b c : I) (i : M) :
    component (N.slotVertex k a b c i) c (lineOne c) =
      N.pure _ _ a b c i (lineOne a) (lineOne b) :=
  (homFromLine c _).apply_symm_apply _

def slotProj (a b c : I) (i : M) : N.tensor (L a) (L b) ⟶ L c :=
  hom fun d => N.desc _ _ d fun u v j =>
    if hi : a = u then if hj : b = v then if i = j then
      (LinearMap.proj ⟨hi⟩).smulRight ((LinearMap.proj ⟨hj⟩).smulRight (fun _ => (1 : k)))
    else 0 else 0 else 0

theorem slot_proj (a b c : I) (i j : N.Slot a b c) :
    N.slotVertex k a b c i ≫ N.slotProj k a b c j = if i = j then 𝟙 _ else 0 := by
  apply from_line_ext
  by_cases h : i = j
  · subst j
    simp [slotProj,i.property]
    funext w
    change (1 : k) * (1 * 1) = 1
    simp
  · have ne : j.val ≠ i.val := fun e => h (Subtype.ext e.symm)
    simp [slotProj,i.property,h,ne]

theorem slot_independent (a b c : I) :
    LinearIndependent k (fun i : N.Slot a b c => N.slotVertex k a b c i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g eq j
  have h := congrArg (fun f => f ≫ N.slotProj k a b c j) eq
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
