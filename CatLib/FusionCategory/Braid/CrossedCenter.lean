/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:16:01 +08:00
-/
module

public import CatLib.FusionCategory.Braid.BlockTensor
public import CatLib.TensorCategory.Crossed.Induction

/-! # Two central lifts from a crossed braiding -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

def positive {Y : C} (hy : γ.component k C 1 Y) : Center C :=
  ⟨Y,{
    β := B.neutralIso hy
    naturality := B.neutralIso_right hy
    monoidal X Z := by
      rw [Iso.eq_inv_comp,← Category.assoc _ _ (α_ X Z Y).inv,← Category.assoc _ _ (α_ _ _ _).inv,Iso.eq_comp_inv,
        Category.assoc]
      exact B.neutralIso_forward hy X Z }⟩

def negative (Y : EquivariantObject G C) : Center C :=
  ⟨Y.obj,{
    β X := (B.exchange X Y).symm
    naturality {X Z} f := by
      change _ ≫ (B.exchange Z Y).inv = (B.exchange X Y).inv ≫ _
      rw [Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
      exact (B.exchange_left f Y).symm
    monoidal X Z := by
      have e : (α_ X Z Y.obj).symm ≪≫ B.exchange (X ⊗ Z) Y ≪≫ (α_ Y.obj X Z).symm =
          whiskerLeftIso X (B.exchange Z Y) ≪≫ (α_ X Y.obj Z).symm ≪≫
          whiskerRightIso (B.exchange X Y) Z := Iso.ext (B.exchange_reverse X Z Y)
      have f := congrArg Iso.inv e
      simp only [Iso.trans_inv,Iso.symm_inv,whiskerLeftIso_inv,whiskerRightIso_inv,
        Category.assoc] at f
      rw [Iso.eq_inv_comp,← Category.assoc _ _ (α_ X Z Y.obj).inv,← Category.assoc _ _ (α_ _ _ _).inv,Iso.eq_comp_inv,
        Category.assoc]
      exact f }⟩

theorem negative_move (Y : EquivariantObject G C) {g : G} {X : C}
    (hx : γ.component k C g X) {p q : Y.obj ⟶ Y.obj}
    (eq : (Y.u g).hom ≫ p = (act C g).map q ≫ (Y.u g).hom) :
    p ▷ X ≫ ((B.negative Y).2.β X).hom = ((B.negative Y).2.β X).hom ≫ X ◁ q := by
  change _ ≫ (B.exchange X Y).inv = (B.exchange X Y).inv ≫ _
  rw [Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp,B.exchange_homogeneous hx]
  rw [withIso_hom,B.naturality_right_assoc,Category.assoc,← comp_whiskerRight,
    ← comp_whiskerRight,eq]
  rfl

end CatLib.CrossedBraiding
