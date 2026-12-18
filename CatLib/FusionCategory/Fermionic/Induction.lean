/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:23:38 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.SuperCenter
public import CatLib.FusionCategory.ModularHeight.BlockRank
public import CatLib.FusionCategory.SuperWitt.MinimalExtension

/-! # Full faithfulness for induction through a diagonal boson -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000

variable {X Y Z : Witt.Model ℂ} (p : Witt.Product X Y Z)

private theorem projection {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (V W J : C) (z : Module.finrank ℂ (V ⟶ W ⊗ J) = 0) :
    Module.finrank ℂ (V ⟶ W ⊗ (𝟙_ C ⊞ J)) = Module.finrank ℂ (V ⟶ W) := by
  let : Subsingleton (V ⟶ W ⊗ J) := Module.finrank_zero_iff.mp z
  let F := tensorLeft W
  let e : (V ⟶ F.obj (𝟙_ C ⊞ J)) ≃ₗ[ℂ] (V ⟶ F.obj (𝟙_ C)) := {
    toFun := fun f => f ≫ F.map biprod.fst
    invFun := fun g => g ≫ F.map biprod.inl
    right_inv := fun g => by simp only [Category.assoc, ← F.map_comp, biprod.inl_fst,
      F.map_id, Category.comp_id]
    left_inv := fun f => by
      have total := (congrArg F.map (biprod.total (X := 𝟙_ C) (Y := J))).trans (F.map_id _)
      have h : f ≫ F.map biprod.snd = 0 := Subsingleton.elim (α := V ⟶ W ⊗ J) _ _
      have a := congrArg (f ≫ ·) total
      simp only [Functor.map_add, Functor.map_comp, Preadditive.comp_add,
        ← Category.assoc, h, zero_comp, add_zero, Category.comp_id] at a
      exact a
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  exact e.finrank_eq.trans (Linear.homCongr ℂ (Iso.refl _) (ρ_ W)).finrank_eq

/-- A nonunit label on the second factor kills the extra summand in every
free-generator Hom on the first factor. -/
theorem diagonal_finrank (f : X.C) {g : Y.C} (hg : IsFermion g) (V W : X.C) :
    Module.finrank ℂ (p.F.obj V ⟶ p.F.obj W ⊗ (𝟙_ Z.C ⊞ (p.F.obj f ⊗ p.G.obj g))) =
      Module.finrank ℂ (V ⟶ W) := by
  let := FusionCategory.simpleUnit (C := Y.C) ℂ
  let := hg.simple
  have z : Module.finrank ℂ (𝟙_ Y.C ⟶ g) = 0 :=
    finrank_hom_simple_simple_eq_zero_of_not_iso ℂ fun e => hg.ne_unit ⟨e.symm⟩
  let a := (ρ_ (p.F.obj V)).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso p.G)
  let b := (α_ (p.F.obj W) (p.F.obj f) (p.G.obj g)).symm ≪≫
    whiskerRightIso (Functor.Monoidal.μIso p.F W f) _
  refine (projection _ _ _ ?_).trans (LinearEquiv.ofBijective
    (p.F.mapLinearMap ℂ) (p.ff.map_bijective V W)).finrank_eq.symm
  rw [(Linear.homCongr ℂ a b).finrank_eq, p.hom_finrank, z, mul_zero]

end CatLib.Fermionic
