/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:59:11 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Obstruction.Paths
public import CatLib.CategoryTheory.Monoidal.CrossedSystemReassociation

/-! # Propagation of the scalar defect from lines to arbitrary pairs -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D] (P : CrossedSystem G D)
    {g h l m n o i j : G}

variable {k : Type*} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable {P} {c : G → G → G → G → kˣ} (H : P.Compatible) (t : P.Defect c)
include H t

theorem Defect.compose (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (V : D) :
    (split ((P.translation g i).lift (P.compose b q u V)) (P.compose b e v V)).hom ≫
        ((c g h l b : k) • (P.omegaAt l p q).hom) ▷ (P.R j b).obj V =
      (split (P.compose o p w ((P.R l b).obj V)) (P.compose b d u V)).hom := by
  have a := (P.translation g i).map_square (P.compose_square b q u V)
  have h₀ : (P.translation g i).lift (Iso.refl ((P.twist n).obj V ⊗ P.factor n b)) =
      (P.translation g i).δ ((P.twist n).obj V) (P.factor n b) := by
    apply Iso.ext
    simp [lift]
  rw [h₀] at a
  have leftPath := a.comp (P.compose_square b e v V)
  have rightPath := (H.compose_linear o p w ((P.twist l).obj V) (P.factor l b)).comp
    (P.compose_square b d u V)
  have r := leftPath.compare rightPath ((c g h l b : k) • (P.omegaAt l p q).hom)
    (by simpa only [longPath,shortPath,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
          whiskerLeftIso_hom,whiskerRightIso_hom,assoc,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul]
        using! (t b p q u d e v w).symm)
    (by simp only [MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,H.cross_modification V p q d e])
  simpa only [split,lift,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    Functor.mapIso_hom,assoc] using! r

theorem Defect.move (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (Z V : D) :
    (P.R g i).map (P.move b q u Z V).hom ≫
        (P.move b e v ((P.R h l).obj Z) V).hom ≫
          ((c g h l b : k) • (P.compose l p q Z).hom) ▷ (P.R j b).obj V =
      (split (P.compose o p w (P.mul l b Z V)) (P.move b d u Z V)).hom := by
  rw [← assoc]
  erw [P.map_split g i (P.move b q u Z V) (P.compose b e v V)]
  have r := (P.translation g i).lift_split
    ((P.translation h o).δ Z ((P.R l b).obj V)) (P.compose b q u V)
  have a := split_left (P.compose b e v V) _ r
  have z := split_extend (H.compose_linear o p w Z ((P.R l b).obj V))
    _ _ _ _ (t.compose H b p q u d e v w V)
  refine Eq.trans ?_ ((congrArg (· ≫ _) a).trans z)
  simp only [CrossedSystem.compose,pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,comp_whiskerRight,assoc,
    FactorTranslation.right,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul]
  rfl

theorem Defect.pair (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (Y Z V : D) :
    (P.R g i).map (P.reassociate b q u Y Z V).hom ≫
        (P.move b e v (P.mul h l Y Z) V).hom ≫
          ((c g h l b : k) • (P.move l p q Y Z).hom) ▷ (P.R j b).obj V =
      (split (P.move o p w Y (P.mul l b Z V)) (P.move b d u Z V)).hom := by
  have a := inner_prefix (P.translation g i) Y (P.move b q u Z V) (P.compose b e v V)
    (P.compose o p w (P.mul l b Z V)) (P.move b d u Z V) ((c g h l b : k) • (P.compose l p q Z).hom)
    (t.move H b p q u d e v w Z V)
  simpa only [reassociate,CrossedSystem.move,split,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    whiskerLeftIso_hom,FactorTranslation.right,assoc,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul] using! a

theorem Defect.pairs (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (X Y Z V : D) :
    (c g h l b : k) • (X ◁ (P.R g i).map (P.reassociate b q u Y Z V).hom ≫
        (P.reassociate b e v X (P.mul h l Y Z) V).hom ≫
        (P.reassociate l p q X Y Z).hom ▷ (P.R j b).obj V) =
      (P.reassociate o p w X Y (P.mul l b Z V)).hom ≫
        (P.reassociate b d u (P.mul g h X Y) Z V).hom := by
  have a := outer_prefix X _ (P.move b e v (P.mul h l Y Z) V)
    (P.move o p w Y (P.mul l b Z V)) (P.move b d u Z V) _ (t.pair H b p q u d e v w Y Z V)
  simpa only [reassociate,Iso.trans_hom,whiskerLeftIso_hom,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul] using! a

end CatLib.CrossedSystem
