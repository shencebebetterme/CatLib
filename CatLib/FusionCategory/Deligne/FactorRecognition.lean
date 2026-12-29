/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:27:16 +08:00
-/
module

public import CatLib.FusionCategory.ImageEquivalence
public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.TensorCategory.Ribbon.Pullback

/-! # Structural recognition of a labeled fusion factor -/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {A C : Type*} [Category* A] [Category* C]
    [FusionCategory k A] [FusionCategory k C]
    (F : A ⥤ C) [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (S : ClosedSimpleClasses k C) {I : Type*} (e : I ≃ SimpleClass A) (f : I ≃ SimpleClass S.Category)
    (p : ∀ i, Nonempty (F.obj (e i).rep ≅ (S.simpleEquiv (f i)).val.rep))

include p ff

theorem tensor_factor [F.Monoidal] : TensorCategory.IsTensorEquivalent k A S.Category := by
  let h := property_of_labels k F ff S e f p
  let := throughEquivalence k F ff S h
  exact ⟨through k F S h,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

variable [BraidedCategory A] [BraidedCategory C] [F.Braided]

theorem braided_factor : TensorCategory.IsBraidedEquivalent k A S.Category := by
  let h := property_of_labels k F ff S e f p
  let := throughEquivalence k F ff S h
  exact ⟨through k F S h,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

theorem ribbon_factor (r : RibbonStructure A) (s : RibbonStructure C)
    (g : ∀ X, F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X)) :
    RibbonStructure.EquivalentOver k r (s.pullback S.property.ι) := by
  let h := property_of_labels k F ff S e f p
  let := throughEquivalence k F ff S h
  apply (RibbonStructure.equivalentOver_iff_isRibbonEquivalent k _ _).mpr
  refine ⟨r.isRibbonTwist,(s.pullback S.property.ι).isRibbonTwist,through k F S h,
    inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance,fun X => ?_⟩
  apply S.property.ι.map_injective
  rw [s.map_pullback]
  exact g X

end CatLib.FusionImage
