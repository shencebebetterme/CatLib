/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:10:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkingTensor
public import CatLib.FusionCategory.Frobenius.LinkingCorner

/-! # Realizing a simple object as a unit summand in a small model -/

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

attribute [local instance] endFusion

abbrev real := x.embed y ⋙ E.functor

instance splitIso (f g : X ⟶ X) : IsIso (δ (x.real x E) f g) := by
  change IsIso (E.functor.map (δ (x.embed x) f g) ≫ δ E.functor _ _)
  infer_instance

def mul (f : X ⟶ Y) (g : Y ⟶ Z) :
    (x.real y E).obj f ⊗ (y.real z E).obj g ≅ (x.real z E).obj (f ≫ g) :=
  Functor.Monoidal.μIso E.functor _ _ ≪≫ E.functor.mapIso (asIso (x.split y z f g)).symm

open scoped Bicategory in
def sandwich (t : S ⟶ S) :
    (x.real x E).obj (𝟙 X) ⊗ (E.functor.obj t ⊗ (y.real y E).obj (𝟙 Y)) ≅
      (x.real y E).obj ((x.i ≫ t) ≫ y.p) := by
  refine whiskerLeftIso _ (Functor.Monoidal.μIso E.functor _ _) ≪≫
    Functor.Monoidal.μIso E.functor _ _ ≪≫ E.functor.mapIso ?_
  change (((x.p ≫ 𝟙 X) ≫ x.i) ≫ t ≫ (y.p ≫ 𝟙 Y) ≫ y.i) ≅
    ((x.p ≫ (x.i ≫ t) ≫ y.p) ≫ y.i)
  exact Iso.refl _ ≪⊗≫ Iso.refl _

variable [SimpleObject X] [SimpleObject Y]

abbrev unit := (x.real x E).obj (𝟙 X)

omit [E.functor.Monoidal] in
theorem unit_simple : Simple (x.unit E) := by
  let := endFusion ℂ X
  exact simple_unit (x.real x E)

def cut : Retract (x.unit E) (𝟙_ A) := by
  let := endFusion ℂ X
  exact support (x.real x E)

theorem supported (f : X ⟶ Y) : block (x.cut E) (y.cut E) ((x.real y E).obj f) := by
  let u := x.cut E
  let v := y.cut E
  let e : x.unit E ⊗ ((x.real y E).obj f ⊗ y.unit E) ≅ (x.real y E).obj f :=
    whiskerLeftIso _ (x.mul y y E f (𝟙 Y)) ≪≫ x.mul x y E _ _ ≪≫
      (x.real y E).mapIso ((Bicategory.leftUnitor _ ) ≪≫ Bicategory.rightUnitor _)
  exact block_of_retract u v (Retract.ofIso e.symm) (tensor_mem_block u v
    (unit_row ℂ u) (columnClosed v _ _ (columnUnit ℂ v).property))

abbrev lift := (block (x.cut E) (y.cut E)).lift (x.real y E) (x.supported y E)

instance liftEssSurj : (x.lift y E).EssSurj where
  mem_essImage T := by
    let t := E.inverse.obj T.obj
    refine ⟨(x.i ≫ t) ≫ y.p,⟨(block (x.cut E) (y.cut E)).isoMk ?_⟩⟩
    exact (x.sandwich y E t).symm ≪≫ whiskerLeftIso _ (whiskerRightIso (E.counitIso.app T.obj) _
      ≪≫ columnIso (y.cut E) ⟨T.obj,T.property.2⟩) ≪≫ rowIso _ _ T

instance liftEquivalence : (x.lift y E).IsEquivalence where
  full := by unfold lift; infer_instance
  faithful := by unfold lift; infer_instance
  essSurj := x.liftEssSurj y E

def equiv : (X ⟶ Y) ≌ Block (x.cut E) (y.cut E) := (x.lift y E).asEquivalence

end Point
end CatLib.Frobenius.Linking
