/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemTranslation

/-! # The line pentagon acting on an arbitrary homogeneous pair -/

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

variable {P}

theorem Compatible.cross_modification (H : P.Compatible) (V : D) (p : g*h = m) (q : h*l = n) (d : m*l = j) (e : g*n = j) :
    (P.twist g).obj ((P.twist h).obj ((P.twist l).obj V)) ◁ (P.omegaAt l p q).hom ≫
        (across (P.chiAt p ((P.twist l).obj V)) (P.chiAt d V)).hom =
      (across (mapCross (c := P.core g) (P.chiAt q V)) (P.chiAt e V)).hom ≫
        (P.omegaAt l p q).hom ▷ (P.twist j).obj V := by
  apply (cancel_epi ((P.psi g ((P.twist h).obj ((P.twist l).obj V)) (P.factor h l)).hom ▷
    P.factor g n ≫ (α_ _ _ _).hom)).mp
  have a := H.modification V p q d e
  simp only [across,FactorTrees.insert,mapCross,psi,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom,Functor.mapIso_hom,comp_whiskerRight,assoc] at a ⊢
  rw [Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,id_comp]
  exact a.symm

variable (H : P.Coherent)
include H

theorem Coherent.base_pentagon (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) :
    ((P.R g i).map (P.omegaAt b q u).hom ≫
      ((P.translation g i).δ (P.factor h l) (P.factor n b)).hom ≫
      (P.twist g).obj (P.factor h l) ◁ (P.omegaAt b e v).hom ≫ (α_ _ _ _).inv) ≫
        (P.omegaAt l p q).hom ▷ P.factor j b =
    (P.compose o p w (P.factor l b)).hom ≫ P.factor g h ◁ (P.omegaAt b d u).hom ≫
      (α_ _ _ _).inv := by
  have a := H.pentagon b p q u d e v w
  simp only [compose,FactorTranslation.right,pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    whiskerLeftIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,assoc] at a ⊢
  exact a

/-- Three translations of a general pair. Modification controls the neutral
input V and (3.1) controls the degree b. -/
theorem Coherent.translation_pentagon (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (V : D) :
    ((P.R g i).map (P.compose b q u V).hom ≫
      ((P.translation g i).δ (P.factor h l) ((P.R n b).obj V)).hom ≫
      (P.twist g).obj (P.factor h l) ◁ (P.compose b e v V).hom ≫ (α_ _ _ _).inv) ≫
        (P.omegaAt l p q).hom ▷ (P.R j b).obj V =
    (P.compose o p w ((P.R l b).obj V)).hom ≫ P.factor g h ◁ (P.compose b d u V).hom ≫
      (α_ _ _ _).inv := by
  have a := (P.translation g i).map_square (P.compose_square b q u V)
  have h₀ : (P.translation g i).lift (Iso.refl ((P.twist n).obj V ⊗ P.factor n b)) =
      (P.translation g i).δ ((P.twist n).obj V) (P.factor n b) := by
    apply Iso.ext
    simp [lift]
  rw [h₀] at a
  have leftPath := a.comp (P.compose_square b e v V)
  have rightPath := (H.compose_linear o p w ((P.twist l).obj V) (P.factor l b)).comp
    (P.compose_square b d u V)
  simpa only [assoc] using! leftPath.compare rightPath (P.omegaAt l p q).hom
    (by simpa only [assoc] using H.base_pentagon b p q u d e v w)
    (H.cross_modification V p q d e)

end CatLib.CrossedSystem
