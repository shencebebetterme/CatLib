/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:55:01 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedComparisons
public import CatLib.CategoryTheory.Monoidal.FactorPentagon
public import CatLib.FusionCategory.Grading.CentralTrees

/-! # The tensorator, pseudonatural comparison and modification in line coordinates -/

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
set_option backward.isDefEq.respectTransparency false

theorem cancelLine_hom (g : G) {V W : D} (e : V.obj ⊗ P.X g ≅ W.obj ⊗ P.X g) :
    (P.cancelLine g e).hom.hom ▷ P.X g = e.hom :=
  congrArg InducedCategory.Hom.hom
    ((P.chart g).toFunctor.map_preimage ((γ.component k C g).homMk e.hom))

/-- Oplax orientation, determined by the chosen intertwiner of the line. -/
def psi (g : G) (V W : D) :
    (P.twist g).obj (V ⊗ W) ≅ (P.twist g).obj V ⊗ (P.twist g).obj W :=
  P.cancelLine g (P.move g (V ⊗ W) ≪≫ (stack (P.move g V) (P.move g W)).symm)

theorem psi_spec (g : G) (V W : D) :
    (P.move g (V ⊗ W)).hom = (P.psi g V W).hom.hom ▷ P.X g ≫
      (stack (P.move g V) (P.move g W)).hom := by
  unfold psi
  rw [cancelLine_hom,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id,comp_id]

theorem chi_spec (g h : G) (V : D) :
    (nest (across (P.move g ((P.twist h).obj V)) (P.move h V)) (P.factorIso g h)).hom =
      (P.chi g h V).hom.hom ▷ P.X (g*h) ≫
        (nest (FactorTrees.append (P.factorIso g h) V.obj) (P.move (g*h) V)).hom := by
  unfold chi
  rw [cancelLine_hom]
  apply (cancel_mono (nest (FactorTrees.append (P.factorIso g h) V.obj) (P.move (g*h) V)).inv).mp
  rw [assoc,Iso.hom_inv_id,comp_id]
  simp only [nest,across,FactorTrees.insert,FactorTrees.append,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,
    Iso.symm_inv,whiskerLeftIso_hom,whiskerRightIso_hom,whiskerLeftIso_inv,whiskerRightIso_inv,assoc]

theorem omega_spec (g h l : G) :
    (liftRight (P.factorIso h l) (P.factorIso g (h*l)) (P.move g (P.factor h l))).hom ≫
      (α_ (P.X g) (P.X h) (P.X l)).inv =
      (P.omega g h l).hom.hom ▷ P.X (g*(h*l)) ≫
        (left (P.factorIso g h) (P.pairAt (mul_assoc g h l))).hom := by
  unfold omega
  rw [cancelLine_hom]
  apply (cancel_mono (left (P.factorIso g h) (P.pairAt (mul_assoc g h l))).inv).mp
  rw [assoc,assoc,Iso.hom_inv_id,comp_id]
  simp only [nest,liftRight,FactorTrees.insert,left,pairAt,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,
    Iso.symm_inv,whiskerLeftIso_hom,whiskerRightIso_hom,whiskerLeftIso_inv,whiskerRightIso_inv,
    whiskerLeft_comp,assoc,associator_inv_naturality_right]
  rfl

end Frame

end CatLib.FusionGrading
