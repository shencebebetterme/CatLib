/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:48:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemCells
public import CatLib.CategoryTheory.Monoidal.IntertwiningUnit

/-! # The product of two lines detected by a unit coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.Image
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
open FactorTrees FactorImage
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {G C D : Type*} [Group G] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  {P : CrossedSystem G C} {J : C ⥤ D} [J.Monoidal]
  {K : C ⥤ D} [K.Monoidal] {g h m : G}
  {A : P.Image J} {B : P.Image K}
open TensorCoefficient
set_option backward.isDefEq.respectTransparency false

open FactorTransport

theorem unit_cross (A : P.Image J) (g : G) :
    Intertwines (A.cross g (𝟙_ C)) (Intertwines.unit (A.line g))
      (J.map (P.psiUnit g).hom ≫ η J) (η J) := by
  let := (P.core g).toMonoidal
  exact Intertwines.tensor_unit (P.twist g ⋙ J) J (A.line g) (A.cross g)
    (fun f => A.natural g f) (fun V W => (A.tensor g V W).symm)

theorem pass_unit {X U V : D} (L : D) (s : U ⊗ X ≅ X ⊗ V) (f : U ⟶ 𝟙_ D) (t : V ⟶ 𝟙_ D)
    (h : Intertwines s (Intertwines.unit X) f t) :
    (FactorSquare.pass s L).hom ≫ X ◁ (t ▷ L ≫ (λ_ L).hom) =
      f ▷ (X ⊗ L) ≫ (λ_ _).hom := by
  dsimp only [FactorSquare.pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  calc
    _ = (α_ _ _ _).inv ≫ (s.hom ≫ X ◁ t) ▷ L ≫ (α_ _ _ _).hom ≫ X ◁ (λ_ L).hom := by monoidal
    _ = _ := by
      unfold Intertwines at h
      rw [← h]
      dsimp only [Intertwines.unit,Iso.trans_hom,Iso.symm_hom]
      monoidal

theorem line_split (A : P.Image J) (p : g*h = m) (Y : C) :
    (A.lineEval p Y).hom =
      (split J ((P.twist g).obj Y) (P.factor g h) (A.line m)).hom ≫
        J.obj ((P.twist g).obj Y) ◁ (A.prodAt p).hom ≫
          (FactorSquare.pass (A.cross g Y) (A.line h)).hom := by
  simp only [lineEval,liftPair,pair_hom,nest,split,Iso.trans_hom,whiskerLeftIso_hom,assoc]
  rfl

def dropUnit (P : CrossedSystem G C) (g h : G) : (P.R g h).obj (𝟙_ C) ≅ P.factor g h :=
  whiskerRightIso (P.psiUnit g) _ ≪≫ λ_ _

@[reassoc] theorem line_unit (A : P.Image J) (p : g*h = m) :
    (A.lineEval p (𝟙_ C)).hom ≫ A.line g ◁ (strip J (A.line h)).hom =
      J.map (dropUnit P g h).hom ▷ A.line m ≫ (A.prodAt p).hom := by
  have h₀ : (FactorSquare.pass (A.cross g (𝟙_ C)) (A.line h)).hom ≫
        A.line g ◁ (strip J (A.line h)).hom =
      (J.map (P.psiUnit g).hom ≫ η J) ▷ _ ≫ (λ_ _).hom :=
    pass_unit _ _ _ _ (A.unit_cross g)
  rw [line_split,assoc,assoc,h₀,whisker_exchange_assoc,leftUnitor_naturality]
  change (δ J _ _ ▷ _ ≫ (α_ _ _ _).hom) ≫ _ = _
  simp only [dropUnit,Iso.trans_hom,whiskerRightIso_hom,J.map_comp,comp_whiskerRight,assoc]
  rw [← associator_naturality_left_assoc,← comp_whiskerRight_assoc,δ_natural_left,
    comp_whiskerRight,assoc]
  have r := split_left_assoc J (P.factor g h) (A.line m) (A.prodAt p).hom
  simp only [split,strip,Iso.trans_hom,assoc] at r
  exact congrArg (_ ≫ ·) r

namespace OnPairs
variable (a : OnPairs A B)

theorem product (p : g*h = m) :
    ((a.base 1).hom.app (P.factor g h) ⊗ₘ (a.line m).hom) ≫ (B.prodAt p).hom =
      (A.prodAt p).hom ≫ ((a.line g).hom ⊗ₘ (a.line h).hom) := by
  rw [← a.formula]
  apply (cancel_epi (J.map (dropUnit P g h).hom ▷ A.line m)).mp
  rw [← assoc,a.natural,assoc,← B.line_unit,← assoc,a.line_square,assoc,← id_tensorHom,
    tensorHom_comp_tensorHom,comp_id]
  have t : (a.obj h (𝟙_ C)).hom ≫ (strip K _).hom = (strip J _).hom ≫ (a.line h).hom := by
    simp [line]
  rw [t,← A.line_unit_assoc]
  simp only [← id_tensorHom,tensorHom_comp_tensorHom,id_comp]

end OnPairs

end CatLib.CrossedSystem.Image
