/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:48:49 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ModuleEilenbergWatts
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings


/-! # Left exact functors preserving products have left adjoints

Watts's two Hom-functor criteria use this implication for the category
of modules and its opposite. A coseparator is available on the module
side by the Grothendieck abelian axioms, and on the opposite side from
the regular module.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Preadditive C]

section

variable {A : Type v} [Category.{u} A] {D : Type w} [Category.{u} D]

/-- The two preservation hypotheses of the Hom versions of Watts's theorem. -/
def Continuous (F : A ⥤ D) : Prop :=
  PreservesFiniteLimits F ∧ ∀ J : Type u, PreservesLimitsOfShape (Discrete J) F

variable (F : A ⥤ D)

theorem continuous_iff [HasLimits A] :
    Continuous F ↔ PreservesLimits F := by
  constructor
  · rintro ⟨h,g⟩
    exact preservesLimits_of_preservesEqualizers_and_products F
  · intro h
    exact ⟨inferInstance, fun _ => inferInstance⟩

theorem continuous_of_adjunction {L : D ⥤ A} (adj : L ⊣ F) : Continuous F := by
  let := adj.isRightAdjoint
  exact ⟨inferInstance, fun _ => inferInstance⟩

variable [HasLimits A] [WellPowered.{u} A] [HasCoseparator A]

theorem right_iff : F.IsRightAdjoint ↔ Continuous F := by
  rw [continuous_iff]
  exact ⟨fun _ => inferInstance, fun _ =>
    isRightAdjoint_of_preservesLimits_of_isCoseparating.{u} (isCoseparator_coseparator A) F⟩

end

variable {D : Type w} [Category.{u} D]

/-- No Noetherian, size-of-generator or finite-generation hypothesis. -/
theorem module_right_iff (F : ModuleCat.{u} R ⥤ D) : F.IsRightAdjoint ↔ Continuous F :=
  right_iff F

/-- For a contravariant functor, products in the source mean direct sums. -/
theorem op_right_iff (F : (ModuleCat.{u} R)ᵒᵖ ⥤ D) : F.IsRightAdjoint ↔ Continuous F :=
  right_iff F

theorem Continuous.additive {E : Type w} [Category.{u} E] [Preadditive E]
    [HasZeroObject C] [HasZeroObject E] [HasLimits C] {F : C ⥤ E} (h : Continuous F) : F.Additive := by
  have := h.1
  exact Functor.additive_of_preserves_binary_products F

end CatLib.Watts
