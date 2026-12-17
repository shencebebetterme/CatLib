/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:48:00 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CenterComparison

/-! # Braided tensor structure on the central comparison

All comparisons are identities on carriers. The two half-braidings on the
tensor product agree by the tensor-product formula for a center.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.CenterAction
open CategoryTheory MonoidalCategory CategoricalGroupAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]

theorem center_η (g : G) : (η (mapEquivalence (act C g))).f = η (act C g) := by
  apply (cancel_epi (ε (act C g))).mp
  have eq := congrArg Center.Hom.f (ε_η (mapEquivalence (act C g)))
  change (ε (mapEquivalence (act C g))).f ≫ (η (mapEquivalence (act C g))).f = 𝟙 _ at eq
  rw [center_ε] at eq
  exact eq.trans (ε_η (act C g)).symm

theorem center_δ (g : G) (X Y : Center C) :
    (δ (mapEquivalence (act C g)) X Y).f = δ (act C g) X.1 Y.1 := by
  apply (cancel_epi (μ (act C g) X.1 Y.1)).mp
  have eq := congrArg Center.Hom.f (μ_δ (mapEquivalence (act C g)) X Y)
  change (μ (mapEquivalence (act C g)) X Y).f ≫ (δ (mapEquivalence (act C g)) X Y).f = 𝟙 _ at eq
  rw [center_μ] at eq
  exact eq.trans (μ_δ (act C g) X.1 Y.1).symm

/-- The unit comparison on carriers. -/
def carrierUnitIso : 𝟙_ (EquivariantObject G C) ≅ carrier (𝟙_ (EquivariantObject G (Center C))) :=
  isoMk (Iso.refl _) fun g => by
    change η (act C g) ≫ 𝟙 _ = (act C g).map (𝟙 _) ≫ (η (mapEquivalence (act C g))).f
    rw [center_η]; erw [(act C g).map_id, Category.id_comp, Category.comp_id]

/-- The tensor comparison on carriers. -/
def carrierTensorIso (X Y : EquivariantObject G (Center C)) :
    carrier X ⊗ carrier Y ≅ carrier (X ⊗ Y) :=
  isoMk (Iso.refl _) fun g => by
    change (δ (act C g) _ _ ≫ _) ≫ 𝟙 _ =
      (act C g).map (𝟙 _) ≫ (δ (mapEquivalence (act C g)) X.obj Y.obj).f ≫ _
    rw [center_δ]; erw [(act C g).map_id, Category.id_comp, Category.comp_id]; rfl

/-- The central unit comparison. -/
def comparisonUnitIso : 𝟙_ (Center (EquivariantObject G C)) ≅
    (comparison G C).obj (𝟙_ _) :=
  Center.isoMk ⟨carrierUnitIso.hom, fun X => Hom.ext (by
    change (𝟙 _ ⊗ₘ 𝟙 X.obj) ≫ ((λ_ X.obj).hom ≫ (ρ_ X.obj).inv) =
      ((λ_ X.obj).hom ≫ (ρ_ X.obj).inv) ≫ (𝟙 X.obj ⊗ₘ 𝟙 _)
    simp)⟩

/-- The central tensor comparison. -/
def comparisonTensorIso (X Y : EquivariantObject G (Center C)) :
    (comparison G C).obj X ⊗ (comparison G C).obj Y ≅ (comparison G C).obj (X ⊗ Y) :=
  Center.isoMk ⟨(carrierTensorIso X Y).hom, fun U => Hom.ext (by
    change (𝟙 _ ⊗ₘ 𝟙 U.obj) ≫ ((X.obj ⊗ Y.obj).2.β U.obj).hom =
      ((α_ _ _ _).hom ≫ (𝟙 X.obj.1 ⊗ₘ (Y.obj.2.β U.obj).hom) ≫ (α_ _ _ _).inv ≫
        ((X.obj.2.β U.obj).hom ⊗ₘ 𝟙 Y.obj.1) ≫ (α_ _ _ _).hom) ≫ (𝟙 U.obj ⊗ₘ 𝟙 _)
    simp)⟩

instance : (comparison G C).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := comparisonUnitIso
  μIso := comparisonTensorIso
  μIso_hom_natural_left := fun f W => Center.ext _ _ (Hom.ext (by
    change (f.hom.f ⊗ₘ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom.f ⊗ₘ 𝟙 W.obj.1)
    simp))
  μIso_hom_natural_right := fun W f => Center.ext _ _ (Hom.ext (by
    change (𝟙 _ ⊗ₘ f.hom.f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 W.obj.1 ⊗ₘ f.hom.f)
    simp))
  associativity := fun X Y Z => Center.ext _ _ (Hom.ext (by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (α_ X.obj.1 Y.obj.1 Z.obj.1).hom =
      (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp))
  left_unitality := fun X => Center.ext _ _ (Hom.ext (by
    change (λ_ X.obj.1).hom = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (λ_ X.obj.1).hom
    simp))
  right_unitality := fun X => Center.ext _ _ (Hom.ext (by
    change (ρ_ X.obj.1).hom = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ X.obj.1).hom
    simp)) }

instance : (comparison G C).Braided where
  braided X Y := Center.ext _ _ (Hom.ext (by
    change 𝟙 _ ≫ (X.obj.2.β Y.obj.1).hom = (X.obj.2.β Y.obj.1).hom ≫ 𝟙 _
    simp))

end CatLib.EquivariantObject.CenterAction
