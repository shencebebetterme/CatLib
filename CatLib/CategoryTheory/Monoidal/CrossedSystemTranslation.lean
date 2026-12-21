/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:11:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystem
public import CatLib.CategoryTheory.Monoidal.FactorTranslation

/-! # Line translation and its comparison on a homogeneous object -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 900000
set_option backward.defeqAttrib.useBackward true
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D] (P : CrossedSystem G D)
    {g h l m n o i j : G}
set_option backward.isDefEq.respectTransparency false

abbrev translation (g h : G) := FactorTranslation.right (P.core g) (P.factor g h)

abbrev R (g h : G) := (P.translation g h).run

/-- Acting first by h and then by g on a pair [Z,l]. -/
def compose (l : G) (p : g*h = m) (q : h*l = n) (Z : D) :
    (P.R g n).obj ((P.R h l).obj Z) ≅ P.factor g h ⊗ (P.R m l).obj Z :=
  (P.translation g n).δ ((P.twist h).obj Z) (P.factor h l) ≪≫
    whiskerLeftIso _ (P.omegaAt l p q) ≪≫ pass (P.chiAt p Z) (P.factor m l)

theorem compose_square (l : G) (p : g*h = m) (q : h*l = n) (Z : D) :
    FactorSquare ((P.translation g n).δ ((P.twist h).obj Z) (P.factor h l))
      (Iso.refl ((P.twist m).obj Z ⊗ P.factor m l)) (P.chiAt p Z)
      (P.omegaAt l p q).hom (P.compose l p q Z).hom := by
  unfold FactorSquare
  rw [Iso.refl_hom,whiskerLeft_id,comp_id]
  rfl

variable {P} (H : P.Compatible)
include H

theorem Compatible.chiAt_tensor (p : g*h = m) (X Y : D) :
    ((P.twist g).map (P.psi h X Y).hom ≫
        (P.psi g ((P.twist h).obj X) ((P.twist h).obj Y)).hom) ▷ P.factor g h ≫
        (stack (P.chiAt p X) (P.chiAt p Y)).hom =
      (P.chiAt p (X ⊗ Y)).hom ≫ P.factor g h ◁ (P.psi m X Y).hom := by
  subst m
  exact H.tensor g h X Y

theorem Compatible.compose_linear (l : G) (p : g*h = m) (q : h*l = n) (X Y : D) :
    FactorSquare ((P.translation g n).lift ((P.translation h l).δ X Y))
      ((P.translation m l).δ X Y) (P.chiAt p X)
      (P.compose l p q Y).hom (P.compose l p q (X ⊗ Y)).hom := by
  refine cancel_split (P.compose_square l p q Y) ?_
  exact (P.compose_square l p q (X ⊗ Y)).change_variables _ _
    ((P.translation g n).two_factors (P.psi h X Y) (P.factor h l))
    (by rw [Iso.refl_hom,id_comp]; exact right_split (P.psi m X Y) (P.factor m l))
    (H.chiAt_tensor p X Y)

theorem Compatible.chiAt_natural (p : g*h = m) {X Y : D} (f : X ⟶ Y) :
    ((P.twist g).map ((P.twist h).map f)) ▷ P.factor g h ≫ (P.chiAt p Y).hom =
      (P.chiAt p X).hom ≫ P.factor g h ◁ (P.twist m).map f := by
  subst m
  exact H.natural g h f

@[reassoc] theorem Compatible.compose_natural (l : G) (p : g*h = m) (q : h*l = n)
    {X Y : D} (f : X ⟶ Y) :
    (P.R g n).map ((P.R h l).map f) ≫ (P.compose l p q Y).hom =
      (P.compose l p q X).hom ≫ P.factor g h ◁ (P.R m l).map f := by
  let v := (P.twist h).map f
  have h₁ := (P.translation g n).natL v (P.factor h l)
  change (P.R g n).map ((P.R h l).map f) ≫ _ = _ at h₁
  simp only [compose,pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,assoc]
  rw [← assoc,h₁,assoc,← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,H.chiAt_natural p f,comp_whiskerRight,assoc,
    associator_naturality_middle]
  rfl

end CatLib.CrossedSystem
