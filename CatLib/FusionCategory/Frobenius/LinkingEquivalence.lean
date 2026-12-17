/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:11:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingReal

/-! # Linear block equivalences and their product comparisons -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory MonoidalCategory Limits BlockMorita LocalBlock
open Functor.OplaxMonoidal
open scoped CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096


open TwoCategory
namespace Point
variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear ℂ (X ⟶ Y)] [LocallyFiniteSemisimple ℂ B] [HasAdjoints B]
    {S X Y Z : B} (x : Point X S) (y : Point Y S) (z : Point Z S)
    {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    (E : (S ⟶ S) ≌ A) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]

attribute [local instance] endFusion unit_simple

variable [SimpleObject X] [SimpleObject Y]

instance equivAdditive : (x.equiv y E).functor.Additive where
  map_add := by
    intro f g s t
    exact ObjectProperty.hom_ext _ ((x.real y E).map_add (f := s) (g := t))

instance equivLinear : (x.equiv y E).functor.Linear ℂ where
  map_smul := by
    intro f g s r
    exact ObjectProperty.hom_ext _ ((x.real y E).map_smul r s)

instance equivMonoidal : (x.equiv x E).functor.Monoidal := by
  let := endFusion ℂ X
  let : Simple ((x.real x E).obj (𝟙_ (X ⟶ X))) := x.unit_simple E
  exact liftMonoidal (x.real x E) (x.supported x E)

def product (f : X ⟶ X) (g : X ⟶ Y) :
    (x.equiv y E).functor.obj (f ≫ g) ≅
      blockTensor (x.cut E) (y.cut E) ((x.equiv x E).functor.obj f)
        ((x.equiv y E).functor.obj g) :=
  (block (x.cut E) (y.cut E)).isoMk (x.mul x y E f g).symm

omit [SimpleObject Y] in
open scoped Bicategory in
theorem distinct (h : IsZero (x.i ≫ y.p)) : IsEmpty (x.unit E ≅ y.unit E) := by
  let u := x.cut E
  have e : x.unit E ⊗ y.unit E ≅ (x.real y E).obj (x.i ≫ y.p) := by
    refine Functor.Monoidal.μIso E.functor _ _ ≪≫ E.functor.mapIso ?_
    change (((x.p ≫ 𝟙 X) ≫ x.i) ≫ (y.p ≫ 𝟙 Y) ≫ y.i) ≅ ((x.p ≫ x.i ≫ y.p) ≫ y.i)
    exact Iso.refl _ ≪⊗≫ Iso.refl _
  have hz := (x.real y E).map_isZero h
  refine ⟨fun f => Simple.not_isZero (x.unit E) ?_⟩
  exact hz.of_iso ((rowIso u u (blockUnit ℂ u)).symm ≪≫ whiskerLeftIso _ f ≪≫ e)

end Point
end CatLib.Frobenius.Linking
