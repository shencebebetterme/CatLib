/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:43:02 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Pairing
public import CatLib.FusionCategory.FusionChannels.Ribbon
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Ribbon duality along a lax monoidal functor

The ribbon twist slides across every pairing `Y ⊗ X ⟶ 𝟙`. A lax monoidal
functor with epi tensorators therefore detects ribbon duality if its source
unit is simple projective and its image admits a nonzero form to the ambient unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- A ribbon twist slides across any form `v : Y ⊗ X ⟶ 𝟙`. Transposing
`v` gives a map `Y ⟶ Xᘁ` to which naturality of the twist applies. -/
theorem RibbonStructure.twist_form {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (r : RibbonStructure C) {Y X : C}
    (v : Y ⊗ X ⟶ 𝟙_ C) :
    Y ◁ r.θ.hom.app X ≫ v = r.θ.hom.app Y ▷ X ≫ v := by
  let g := tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C) v ≫ (λ_ _).hom
  have fac : g ▷ X ≫ ε_ X (Xᘁ) = v := by
    apply (tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C)).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
    simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  erw [← fac, whisker_exchange_assoc g (r.θ.hom.app X),
    r.twist_evaluation (inferInstance : ExactPairing X (Xᘁ : C)),
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congrArg (fun u : Y ⟶ Xᘁ => u ▷ X ≫ ε_ X (Xᘁ)) (r.θ.hom.naturality g)

/-- For a simple projective `S`, any nonzero `ℓ : F(S) ⟶ T` detects maps
to `S` by `f ↦ ℓ ∘ F(f)`, since each nonzero difference splits onto `S`. -/
theorem map_comp_injective_of_simple_projective {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] {S : C} [Simple S]
    [Projective S] {T : D} (ℓ : F.obj S ⟶ T) (hℓ : ℓ ≠ 0) (Y : C) :
    Function.Injective (fun f : Y ⟶ S => F.map f ≫ ℓ) := by
  intro f g eq
  by_contra ne
  let d := f - g
  let : Epi d := epi_of_nonzero_to_simple (sub_ne_zero.mpr ne)
  let s := Projective.factorThru (𝟙 S) d
  have sd : s ≫ d = 𝟙 S := Projective.factorThru_comp _ _
  have zero : F.map d ≫ ℓ = 0 := by simp [d, Preadditive.sub_comp, eq]
  apply hℓ
  calc
    ℓ = F.map (s ≫ d) ≫ ℓ := by simp [sd]
    _ = 0 := by rw [Functor.map_comp, Category.assoc, zero, Limits.comp_zero]

/-- If `F(θ_X) = θ_{F X}`, epi tensorators and a nonzero form on `F(𝟙)`
transfer the ribbon equation `(θ_X)ᘁ = θ_{Xᘁ}` to a category with simple projective unit. -/
theorem BraidingTwist.isRibbon_of_laxMonoidal {D C : Type*}
    [Category* D] [Abelian D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]
    [Simple (𝟙_ D)] [Projective (𝟙_ D)]
    [Category* C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (F : D ⥤ C) [F.Additive] [F.LaxMonoidal] [∀ X Y, Epi (μ F X Y)]
    (ℓ : F.obj (𝟙_ D) ⟶ 𝟙_ C) (hℓ : ℓ ≠ 0) (t : BraidingTwist D)
    (r : RibbonStructure C) (ht : ∀ X, F.map (t.θ.hom.app X) = r.θ.hom.app (F.obj X)) :
    t.IsRibbon := by
  apply t.isRibbon_of_evaluation
  intro X
  let Y := (Xᘁ : D)
  apply map_comp_injective_of_simple_projective F ℓ hℓ
  apply (cancel_epi (μ F Y X)).mp
  change μ F Y X ≫ F.map (Y ◁ t.θ.hom.app X ≫ ε_ X Y) ≫ ℓ =
    μ F Y X ≫ F.map (t.θ.hom.app Y ▷ X ≫ ε_ X Y) ≫ ℓ
  simp only [Functor.map_comp, Category.assoc, ← μ_natural_right_assoc, ← μ_natural_left_assoc, ht]
  exact r.twist_form (μ F Y X ≫ F.map (ε_ X Y) ≫ ℓ)

end CatLib
