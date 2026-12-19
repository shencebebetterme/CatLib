/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:33:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CoherentOuterAction
public import CatLib.CategoryTheory.Monoidal.CrossedSystemReassociation

/-! # Evaluation of crossed products in the original grading -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

open Category FactorTrees
set_option backward.defeqAttrib.useBackward true
variable {g h l m n i : G}
set_option backward.isDefEq.respectTransparency false

def lineEval (p : g*h = m) (Y : D) :
    ((P.system.R g h).obj Y).obj ⊗ P.X m ≅ P.X g ⊗ (Y.obj ⊗ P.X h) :=
  liftRight (Iso.refl _) (P.pairAt p) (P.move g Y)

def evalIso (p : g*h = m) (X Y : D) :
    (P.system.mul g h X Y).obj ⊗ P.X m ≅ (X.obj ⊗ P.X g) ⊗ (Y.obj ⊗ P.X h) :=
  nest (FactorTrees.append (Iso.refl _) _) (P.lineEval p Y)

theorem compose_eval (l : G) (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i)
    (Z : D) :
    (liftRight (P.lineEval q Z) (P.pairAt e) (P.move g ((P.system.R h l).obj Z))).hom ≫
        (α_ (P.X g) (P.X h) (Z.obj ⊗ P.X l)).inv =
      (P.system.compose l p q Z).hom.hom ▷ P.X i ≫
        (nest (FactorTrees.append (P.pairAt p) _) (P.lineEval d Z)).hom := by
  unfold CrossedSystem.compose
  rw [P.system_chiAt,P.system_omegaAt]
  simp only [FactorTranslation.right, FactorSquare.pass, FactorTrees.insert, Iso.trans_hom,
    whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, comp_id, assoc]
  exact lift_insert (Iso.refl _) (P.pairAt q) (P.pairAt e) (P.pairAt p) (P.pairAt d)
    _ _ _ _ _ _ _ _ (P.psi_spec g ((P.twist h).obj Z) (P.factor h l))
    ((P.lineTail l).compare_spec p q d e) (P.chiAt_spec p Z)

theorem move_eval (l : G) (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i)
    (Y Z : D) :
    (liftRight (P.evalIso q Y Z) (P.pairAt e) (P.move g (P.system.mul h l Y Z))).hom ≫
        (α_ (P.X g) (Y.obj ⊗ P.X h) (Z.obj ⊗ P.X l)).inv =
      (P.system.move l p q Y Z).hom.hom ▷ P.X i ≫
        (nest (FactorTrees.append (P.lineEval p Y) _) (P.lineEval d Z)).hom := by
  simp only [CrossedSystem.move,FactorSquare.split,FactorTranslation.right,Iso.trans_hom,assoc]
  exact lift_append (Iso.refl _) (P.lineEval q Z) (P.pairAt e) (P.pairAt p) (P.lineEval d Z)
    _ _ _ _ _ (P.psi_spec g Y ((P.system.R h l).obj Z)) (P.compose_eval l p q d e Z)

theorem reassociate_eval (l : G) (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i)
    (X Y Z : D) :
    (nest (FactorTrees.append (Iso.refl (X.obj ⊗ P.X g)) _)
      (liftRight (P.evalIso q Y Z) (P.pairAt e) (P.move g (P.system.mul h l Y Z)))).hom ≫
        (α_ _ _ _).inv =
      (P.system.reassociate l p q X Y Z).hom.hom ▷ P.X i ≫
        (nest (FactorTrees.append (P.evalIso p X Y) _) (P.lineEval d Z)).hom :=
  append_inner (Iso.refl _) _ (P.lineEval p Y) (P.lineEval d Z) _ (P.move_eval l p q d e Y Z)

end Frame

end CatLib.FusionGrading
