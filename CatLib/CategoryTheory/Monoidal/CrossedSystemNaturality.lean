/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:17:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemReassociation

/-! # Naturality of crossed-product reassociation -/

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

variable {A A' B B' X X' Y Y' Z Z' : D}

abbrev mulMap (g h : G) (f : X ⟶ X') (r : Y ⟶ Y') :
    P.mul g h X Y ⟶ P.mul g h X' Y' := f ⊗ₘ (P.R g h).map r

theorem split_natural (a : A ≅ X ⊗ B) (a' : A' ≅ X' ⊗ B')
    (b : B ≅ Y ⊗ Z) (b' : B' ≅ Y' ⊗ Z') (r : A ⟶ A') (s : B ⟶ B')
    (f : X ⟶ X') (u : Y ⟶ Y') (v : Z ⟶ Z')
    (h : r ≫ a'.hom = a.hom ≫ (f ⊗ₘ s)) (k : s ≫ b'.hom = b.hom ≫ (u ⊗ₘ v)) :
    r ≫ (split a' b').hom = (split a b).hom ≫ ((f ⊗ₘ u) ⊗ₘ v) := by
  simp only [split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,← id_tensorHom,assoc]
  rw [← assoc,h,assoc,tensorHom_comp_tensorHom_assoc,comp_id,k,
    ← associator_inv_naturality,tensorHom_comp_tensorHom_assoc,id_comp]

theorem translation_natural (g h : G) (f : X ⟶ X') (u : Y ⟶ Y') :
    (P.R g h).map (f ⊗ₘ u) ≫ ((P.translation g h).δ X' Y').hom =
      ((P.translation g h).δ X Y).hom ≫ ((P.twist g).map f ⊗ₘ (P.R g h).map u) := by
  change (P.translation g h).run.map _ ≫ _ = _
  rw [tensorHom_def,Functor.map_comp,assoc,FactorTranslation.natR,
    FactorTranslation.natL_assoc,tensorHom_def]

variable {P} (H : P.Compatible)
include H

@[reassoc] theorem Compatible.move_natural (l : G) (p : g*h = m) (q : h*l = n)
    (u : Y ⟶ Y') (v : Z ⟶ Z') :
    (P.R g n).map (P.mulMap h l u v) ≫ (P.move l p q Y' Z').hom =
      (P.move l p q Y Z).hom ≫ ((P.R g h).map u ⊗ₘ (P.R m l).map v) := by
  have e := split_natural _ _ (P.compose l p q Z) (P.compose l p q Z') _ _
    ((P.twist g).map u) (𝟙 (P.factor g h)) ((P.R m l).map v)
    (P.translation_natural g n u ((P.R h l).map v))
    (by rw [id_tensorHom]; exact H.compose_natural l p q v)
  rw [tensorHom_id] at e
  exact e

@[reassoc] theorem Compatible.reassociate_natural (l : G) (p : g*h = m) (q : h*l = n)
    (f : X ⟶ X') (u : Y ⟶ Y') (v : Z ⟶ Z') :
    P.mulMap g n f (P.mulMap h l u v) ≫ (P.reassociate l p q X' Y' Z').hom =
      (P.reassociate l p q X Y Z).hom ≫ P.mulMap m l (P.mulMap g h f u) v := by
  have a := H.move_natural l p q u v
  simp only [reassociate,mulMap,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    ← id_tensorHom,assoc] at a ⊢
  rw [tensorHom_comp_tensorHom_assoc,comp_id,a,← associator_inv_naturality,
    tensorHom_comp_tensorHom_assoc,id_comp]

end CatLib.CrossedSystem
