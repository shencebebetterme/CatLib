/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon

public import CatLib.TensorCategory.Ribbon.Balancing
public import CatLib.TensorCategory.Pivotal.Chosen
public import CatLib.TensorCategory.ExactPairing

/-! # Calculations with a chosen ribbon structure

The twist and pivot here come from one `RibbonStructure` on the given
braided category. A right dual for each object suffices.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
attribute [class] RibbonStructure

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Assemble a ribbon structure from objectwise isomorphisms. -/
@[instance_reducible] def RibbonStructure.ofComponents (e : ∀ X : C, X ≅ X)
    (nat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (e Y).hom = (e X).hom ≫ f)
    (tensor : ∀ X Y : C, (e (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((e X).hom ⊗ₘ (e Y).hom))
    (dual : ∀ X : C, (e Xᘁ).hom = (e X).homᘁ) : RibbonStructure C where
  θ := NatIso.ofComponents e (fun f => nat f)
  tensor X Y := by simpa only [doubleBraiding, Iso.trans_hom, Category.assoc] using! tensor X Y
  ribbon X := (dual X).symm

namespace ChosenRibbon
variable [r : RibbonStructure C]

/-- Component of the balancing automorphism. -/
abbrev twist (X : C) : X ≅ X := r.θ.app X

@[reassoc] theorem twist_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (twist Y).hom = (twist X).hom ≫ f :=
  r.θ.hom.naturality f

@[reassoc] theorem twist_tensor (X Y : C) :
    (twist (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((twist X).hom ⊗ₘ (twist Y).hom) :=
  r.tensor.app_tensor X Y

theorem twist_rightDual (X : C) : (twist Xᘁ).hom = (twist X).homᘁ :=
  (r.ribbon X).symm

theorem twist_tensorUnit : twist (𝟙_ C) = Iso.refl _ :=
  Iso.ext (FusionCenter.twist_tensorUnit r.toBraidingTwist)

/-- Use the chosen ribbon structure when a pivotal calculation needs a pivot. -/
instance pivotalCategory : PivotalStructure C := r.toBraidingTwist.toPivotal

/-- The categorical dimension induced by a ribbon is its ribbon dimension. -/
theorem dim_eq_ribbonDim (X : C) :
    ChosenPivotal.dim X = TensorCategory.ribbonDim r.θ X := by
  rw [TensorCategory.ribbonDim, TensorCategory.ribbonTrace, Category.id_comp]
  rfl

end ChosenRibbon
end CatLib
