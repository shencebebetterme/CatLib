/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:47:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterOpposite
public import CatLib.TensorCategory.Module.CentralTranslationComparison

/-!
# Moving central objects across the regular bimodule

For the regular `(C,C)`-bimodule the canonical central comparison
`Z ⊗ m ≅ m ⊗ Z` is the half-braiding. This identifies the intermediate
transport `Z(C) ⥤ Z(Cᴹᵒᵖ)` explicitly and fixes the tensorator convention.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- The comparison `χ(Z,m) = β_Z(m)` on the regular bimodule. -/
def CentralTranslationComparison.regular :
    CentralTranslationComparison C (CenterOpposite.functor C) where
  iso Z m := Z.2.β m
  naturality Z {_ _} f := Z.2.naturality f
  naturality_center f m := f.comm m
  left Z X m := by
    simp only [Category.assoc, centralActionIso, Iso.trans_hom]
    exact Z.2.monoidal X m
  right Z Y m := by
    change (Z.2.β (m ⊗ Y.unmop)).hom ≫ (α_ m Y.unmop Z.1).hom ≫
        m ◁ (Z.2.β Y.unmop).inv ≫ (α_ m Z.1 Y.unmop).inv =
      (α_ Z.1 m Y.unmop).inv ≫ (Z.2.β m).hom ▷ Y.unmop
    rw [Z.2.monoidal]
    simp
  tensor Z W m := by
    change (α_ Z.1 W.1 m).inv ≫ ((Z ⊗ W).2.β m).hom =
      Z.1 ◁ (W.2.β m).hom ≫ (Z.2.β (m ⊗ W.1)).hom ≫
        (α_ m W.1 Z.1).hom ≫ m ◁ (μ (CenterOpposite.functor C) Z W).f.unmop
    simp

end CatLib
