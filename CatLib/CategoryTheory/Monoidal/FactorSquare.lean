/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:07:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorTransport

/-! # Extending factor comparisons by a neutral tensor factor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
open FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

def FactorSquare.pass (c : A ⊗ K ≅ K ⊗ B) (V : C) := FactorTrees.insert c (Iso.refl (B ⊗ V))

/-- After splitting off a variable factor, the comparison f is the fixed
comparison q followed by passage of the variable through K. -/
def FactorSquare (x : X ≅ A ⊗ U) (y : Y ≅ B ⊗ V) (c : A ⊗ K ≅ K ⊗ B)
    (q : U ⟶ K ⊗ V) (f : X ⟶ K ⊗ Y) : Prop :=
  f ≫ K ◁ y.hom = x.hom ≫ A ◁ q ≫ (FactorSquare.pass c V).hom

namespace FactorSquare
variable {x : X ≅ A ⊗ U} {y : Y ≅ B ⊗ V} {z : Z ≅ D ⊗ W}
    {c : A ⊗ K ≅ K ⊗ B} {d : B ⊗ L ≅ L ⊗ D}
    {q : U ⟶ K ⊗ V} {f : X ⟶ K ⊗ Y} {r : V ⟶ L ⊗ W} {g : Y ⟶ L ⊗ Z}

theorem pass_natural (c : A ⊗ K ≅ K ⊗ B) (r : V ⟶ W) :
    (pass c V).hom ≫ K ◁ B ◁ r = A ◁ K ◁ r ≫ (pass c W).hom := by
  dsimp only [pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  calc
    _ = (α_ _ _ _).inv ≫ (c.hom ▷ V ≫ (K ⊗ B) ◁ r) ≫ (α_ _ _ _).hom := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem pass_across (c : A ⊗ K ≅ K ⊗ B) (d : B ⊗ L ≅ L ⊗ D) (W : C) :
    (pass c (L ⊗ W)).hom ≫ K ◁ (pass d W).hom ≫ (α_ K L (D ⊗ W)).inv =
      A ◁ (α_ K L W).inv ≫ (pass (across c d) W).hom := by
  dsimp only [pass,across,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  monoidal

theorem comp (a : FactorSquare x y c q f) (b : FactorSquare y z d r g) :
    FactorSquare x z (across c d) (q ≫ K ◁ r ≫ (α_ K L W).inv)
      (f ≫ K ◁ g ≫ (α_ K L Z).inv) := by
  unfold FactorSquare at *
  rw [assoc,assoc,← associator_inv_naturality_right,← whiskerLeft_comp_assoc,b,
    whiskerLeft_comp,assoc,← assoc,a]
  simp only [whiskerLeft_comp,assoc]
  rw [← assoc (pass c V).hom,pass_natural,assoc,pass_across]

theorem compare {d : A ⊗ L ≅ L ⊗ B} {r : U ⟶ L ⊗ V} {g : X ⟶ L ⊗ Y}
    (a : FactorSquare x y c q f) (b : FactorSquare x y d r g)
    (p : K ⟶ L) (h : q ≫ p ▷ V = r) (k : A ◁ p ≫ d.hom = c.hom ≫ p ▷ B) :
    f ≫ p ▷ Y = g := by
  unfold FactorSquare at *
  apply (cancel_mono (L ◁ y.hom)).mp
  rw [assoc,← whisker_exchange,← assoc,a,b,← h,whiskerLeft_comp]
  simp only [pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,assoc]
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,k,comp_whiskerRight,
    assoc,associator_naturality_left]

def split (x : X ≅ A ⊗ U) (u : U ≅ D ⊗ M) :
    X ≅ (A ⊗ D) ⊗ M := x ≪≫ whiskerLeftIso A u ≪≫ (α_ _ _ _).symm

theorem pass_stack (c : A ⊗ K ≅ K ⊗ B) (b : D ⊗ K ≅ K ⊗ E) (N : C) :
    (α_ A D (K ⊗ N)).inv ≫ (pass (stack c b) N).hom =
      A ◁ (pass b N).hom ≫ (pass c (E ⊗ N)).hom ≫ K ◁ (α_ B E N).inv := by
  dsimp only [pass,stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  monoidal

theorem cancel_split {u : U ≅ D ⊗ M} {v : V ≅ E ⊗ N}
    {b : D ⊗ K ≅ K ⊗ E} {p : M ⟶ K ⊗ N}
    (a : FactorSquare u v b p q)
    (h : FactorSquare (split x u) (split y v) (stack c b) p f) : FactorSquare x y c q f := by
  unfold FactorSquare at *
  simp only [split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerLeft_comp,assoc] at h
  rw [← associator_inv_naturality_right_assoc,pass_stack] at h
  apply (cancel_mono (K ◁ B ◁ v.hom ≫ K ◁ (α_ B E N).inv)).mp
  rw [assoc,h,assoc,assoc,← assoc (pass c V).hom,pass_natural,assoc,
    ← whiskerLeft_comp_assoc A q,a]
  simp only [whiskerLeft_comp,assoc]

theorem change_variables {x' : X ≅ D ⊗ U} {y' : Y ≅ E ⊗ V}
    {b : D ⊗ K ≅ K ⊗ E} (h : FactorSquare x y c q f)
    (p : A ⟶ D) (r : B ⟶ E)
    (hx : x.hom ≫ p ▷ U = x'.hom) (hy : y.hom ≫ r ▷ V = y'.hom)
    (hc : p ▷ K ≫ b.hom = c.hom ≫ K ◁ r) :
    FactorSquare x' y' b q f := by
  unfold FactorSquare at *
  rw [← hx,← hy,whiskerLeft_comp,← assoc,h]
  simp only [pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,assoc]
  rw [← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,hc,comp_whiskerRight,assoc,associator_naturality_middle]

end FactorSquare

end CatLib
