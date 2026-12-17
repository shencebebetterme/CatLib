/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:44:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterJoint
public import CatLib.FusionCategory.Frobenius.LocalInternalEnd
public import CatLib.FusionCategory.Dimension.FiniteSum
public import CatLib.FusionCategory.Dimension.Gap

/-! # Full-center decomposition by simple modules -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom FusionCenter
open scoped MonoidalLeftAction MonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A : C} [MonObj A] (P : FullCenter A)
local notation "M" => RightModules A
local notation "Z" => Sigma.fst P.obj

attribute [local instance] centerRigid
variable [Fintype (SimpleClass (RightModules A))]
  {H : SimpleClass (RightModules A) → C}
  (r : ∀ i : SimpleClass (RightModules A), ModuleInternalHom C i.rep i.rep (H i))
local instance (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [Nonempty (SimpleClass (RightModules A))]
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) («M» := RightModules A))
include ss irr

omit [Fintype (SimpleClass (RightModules A))] in
theorem fpDim_underlying :
    fusionFPDim ℂ P.obj.1 = fusionGlobalFPDim (C := C) ℂ := by
  let := FusionCategory.center ℂ C
  have h := P.lagrangian ℂ ss irr
  have e := h.2
  rw [globalFPDim_center_of_fusion] at e
  rw [fpDim_center_underlying]
  have pos := fusionFPDim_pos_of_nonzero ℂ P.obj h.1.not_isZero
  nlinarith [fusionGlobalFPDim_nonneg (C := C) ℂ]

/-- Kong–Runkel, Proposition 4.3. The projections of this isomorphism
are the algebra maps given by evaluation on each simple module. -/
theorem joint_isIso : IsIso (P.joint r) := by
  let := RightModules.finiteAbelian ℂ (Mon.mk A)
  let := RightModules.linearModuleCategory ℂ A
  obtain ⟨d,⟨hd,norm⟩,_⟩ := existsUnique_moduleFPDimension ℂ irr ss
  have dim : fusionFPDim ℂ (⨁ H) = fusionGlobalFPDim (C := C) ℂ := by
    rw [fusionFPDim_biproduct,← norm]
    exact Finset.sum_congr rfl fun i _ => Frobenius.Local.internalEnd_fpDim hd irr ss norm (r i)
  let := P.joint_mono r ss
  by_contra h
  have gap := fusionFPDim_gap_of_mono ℂ (P.joint r) h
  rw [P.fpDim_underlying ss irr,dim] at gap
  exact (not_le_of_gt (lt_add_one _)) gap

end CatLib.FullCenter
