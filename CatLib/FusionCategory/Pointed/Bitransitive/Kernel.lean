/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:47:04 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.EquivalenceCriterion
public import CatLib.FusionCategory.Center.DominantMorita
public import CatLib.TensorCategory.Center.InverseCriterion
public import CatLib.TensorCategory.Module.Orbit.Lines

/-! # The right translation kernel for pointed bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction MonoidalRightAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.reverseTensor
  monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D M : Type (max u v)}
    [Category.{v} C] [Category.{v} D] [Category.{v} M]
    [FusionCategory k C] [FusionCategory k D]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [LinearModuleCategory C M k] [LinearModuleCategory Dᴹᵒᵖ M k]
    (b : BimoduleCategory C D M)
    (ss : ∀ m : M, IsFiniteSemisimple m)
local notation "R" => b.dualTranslations k

omit [IsAlgClosed k] [CharZero k] [FiniteAbelianCategory k M] [LinearModuleCategory C M k] in
theorem trivial_translation_iff (Y : D) :
    Nonempty ((R).obj (mop Y) ≅ 𝟙_ (DualModuleCategory C M k)) ↔
      Nonempty (b.rightTranslations.obj Y ≅ ModuleFunctor.id C M) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(rightExactModuleFunctor C M M k).ι.mapIso e.unmop⟩
  · rintro ⟨e⟩
    exact ⟨(ObjectProperty.isoMk (rightExactModuleFunctor C M M k) (X := (b.rightExactTranslations k).obj Y)
      (Y := (𝟙_ (DualModuleCategory C M k)).unmop) e).mop⟩

omit [IsAlgClosed k] [CharZero k] in
include ss in
theorem transitive_of_equivalence (e : (R).IsEquivalence) :
    IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  let A := b.toMorita k e
  apply indecomposable_of_simple_quotients ss
  intro i j
  exact (A.dual.reachable A.exactAction i j).exists_translate_epi k A.exactAction

omit [CharZero k] [IsAlgClosed k] in
theorem pointed_reverse (pt : IsPointedTensorCategory (C := D)) :
    IsPointedTensorCategory (C := Dᴹᵒᵖ) := by
  intro X s
  have h : Simple X.unmop := simple_obj (unmopEquiv D).functor X
  obtain ⟨Y,⟨e⟩,⟨f⟩⟩ := pt X.unmop h
  exact ⟨mop Y,⟨f.mop⟩,⟨e.mop⟩⟩

include ss in
/-- For a pointed right category of the same dimension, right translation
is an equivalence precisely for a transitive left action with trivial kernel. -/
theorem pointed_kernel_iff [Nonempty (SimpleClass M)] (pt : IsPointedTensorCategory (C := D))
    (dim : fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k) :
    (R).IsEquivalence ↔ IsIndecomposableSemisimpleAction (C := C) (M := M) ∧
      ∀ Y : D, Simple Y → Nonempty (b.rightTranslations.obj Y ≅ ModuleFunctor.id C M) →
        Nonempty (Y ≅ 𝟙_ D) := by
  constructor
  · intro e
    refine ⟨b.transitive_of_equivalence k ss e,fun Y _ h => ?_⟩
    obtain ⟨u⟩ := (b.trivial_translation_iff k Y).mpr h
    exact ⟨((R).preimageIso (u ≪≫ Functor.Monoidal.εIso (R))).unmop⟩
  rintro ⟨irr,ker⟩
  let := DualModuleCategory.fusion (C := C) k ss irr
  let := (DualModuleCategory.fusion (C := C) k ss irr).rigid
  have d := (DualModuleCategory.globalFPDim (C := C) k ss irr).trans
    (dim.symm.trans (fusionGlobalFPDim_reverse (C := D) k).symm)
  apply (pointed_equivalence_iff k (R) (pointed_reverse k pt) d).mpr
  intro Y sy h
  obtain ⟨i⟩ := ker Y.unmop (simple_obj (unmopEquiv D).functor Y)
    ((b.trivial_translation_iff k Y.unmop).mp h)
  exact ⟨i.mop⟩

end CatLib.BimoduleCategory
