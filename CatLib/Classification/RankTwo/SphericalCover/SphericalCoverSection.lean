/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.SphericalCoverDimensionsDescent
public import CatLib.Classification.RankTwo.Pivotal.PivotalSquare
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # The fully faithful tensor section of rank-two sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo.SphericalCover

open CatLib.SphericalCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2) (p : PivotalStructure C)

attribute [local instance] canonicalMonoidal canonicalAbelian canonicalForgetMonoidal

/-- The pivot supplies a normalized lift on every object and its naturality
lifts every morphism to the sphericalization. -/
def sectionFunctor : C ⥤ Cover h where
  obj X := ⟨X, p.iso.app X, pivotal_square_eq_fourthDual h p X⟩
  map f := ⟨f, p.iso.hom.naturality f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (sectionFunctor h p).Additive where map_add := by intros; rfl
instance : (sectionFunctor h p).Linear ℂ where map_smul := by intros; rfl

instance : (sectionFunctor h p).Full where map_surjective u := ⟨u.1, Subtype.ext rfl⟩
instance : (sectionFunctor h p).Faithful where map_injective := fun he => congrArg Subtype.val he

/-- The section is exact, since it is additive and each short exact sequence
in the fusion category splits. -/
theorem sectionFunctor_exact : PreservesFiniteLimits (sectionFunctor h p) ∧
    PreservesFiniteColimits (sectionFunctor h p) := by
  apply (((sectionFunctor h p).exact_tfae).out 1 4).mp
  intro S hs
  let := FusionCategory.projective ℂ S.X₃
  exact (hs.splittingOfProjective.map _).shortExact

/-- The section and the forgetful functor compose to the identity. -/
def sectionForgetIso : sectionFunctor h p ⋙ forget (rankTwoFourthDual h) ≅ 𝟭 C := Iso.refl _

def sectionUnit : 𝟙_ (Cover h) ≅ (sectionFunctor h p).obj (𝟙_ C) :=
  isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ p.iso.hom.app (𝟙_ C) = (rankTwoLift h (𝟙_ C)).1.hom ≫ (doubleDual C).map (𝟙 _)
    rw [pivotal_unit_component, rankTwoLift_unit, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])

def sectionTensor (X Y : C) :
    (sectionFunctor h p).obj X ⊗ (sectionFunctor h p).obj Y ≅ (sectionFunctor h p).obj (X ⊗ Y) :=
  isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ p.iso.hom.app (X ⊗ Y) =
      ((p.iso.hom.app X ⊗ₘ p.iso.hom.app Y) ≫ (doubleDualTensor X Y).hom) ≫ (doubleDual C).map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, p.tensor])

instance : (sectionFunctor h p).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := sectionUnit h p
  μIso := sectionTensor h p
  μIso_hom_natural_left {X Y} f T := Subtype.ext (by
    change f ▷ T ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ T
    simp)
  μIso_hom_natural_right {X Y} T f := Subtype.ext (by
    change T ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ T ◁ f
    simp)
  associativity X Y Z := Subtype.ext (by
    change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
    simp)
  left_unitality X := Subtype.ext (by
    change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
    simp)
  right_unitality X := Subtype.ext (by
    change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom
    simp) }

instance : (sectionForgetIso h p).hom.IsMonoidal where
  unit := by change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 (𝟙_ C); simp
  tensor X Y := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _
    simp

/-- Ostrik's tensor section, obtained from the spherical pivot constructed by
purity of the two signed multiplicities. -/
abbrev sphericalSection : C ⥤ Cover h := sectionFunctor h (rankTwo_admits_spherical h).choose

/-- The strong monoidal section is a right inverse to forgetting the lift. -/
abbrev sphericalSectionForgetIso : sphericalSection h ⋙ forget (rankTwoFourthDual h) ≅ 𝟭 C :=
  sectionForgetIso h (rankTwo_admits_spherical h).choose

end CatLib.RankTwo.SphericalCover
