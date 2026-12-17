/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:02:03 +08:00
-/
module

public import CatLib.Modular.WZW.RibbonProjection

/-! # Passing tensor decompositions through the WZW trace quotient

A decomposition of graded modules lifts to the full ribbon subcategory.
A simple complement with zero pivotal dimension vanishes upon projection.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBiproducts
variable {t : DynkinType} {k : ℕ} [BraidedCategory (t.WeightModules k)]

theorem projected_zero (X : t.RibbonAmbient k) [Simple X.obj]
    (h : ((t.weightPivotal k).dim X.obj).asHom.val.hom.hom (1 : ℂ) = 0) :
    IsZero ((t.ambientProjection k).obj X) := by
  have := t.simple_ambient k X
  apply ((t.ambientCyclicTrace k).isZero_project_iff (indecomposable_of_simple X)).mpr
  change ((t.ambientRibbon k).trace (𝟙 X)).asHom = 0
  apply (t.ambientScalar k).injective
  rw [ambientScalar_dimension, map_zero]
  exact h

/-- A two-term tensor decomposition, transferred from the weight category. -/
def projectedSplit (X Y Z W : t.RibbonAmbient k) (e : X.obj ⊗ Y.obj ≅ Z.obj ⊞ W.obj) :
    (t.ambientProjection k).obj X ⊗ (t.ambientProjection k).obj Y ≅
      (t.ambientProjection k).obj Z ⊞ (t.ambientProjection k).obj W := by
  let I := (t.weightBalancing k).ribbonObjects.ι
  let F := t.ambientProjection k
  let l : X ⊗ Y ≅ Z ⊞ W :=
    (t.weightBalancing k).ribbonObjects.isoMk (e ≪≫ (I.mapBiprod Z W).symm)
  exact F.mapIso l ≪≫ F.mapBiprod Z W

def drop_zero {C : Type*} [Category* C] [HasZeroMorphisms C]
    (X Y : C) [HasBinaryBiproduct X Y] (h : IsZero Y) : X ⊞ Y ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext
    · simp
    · exact h.eq_of_tgt _ _
  inv_hom_id := biprod.inl_fst

/-- A negligible complement may be discarded after projection. -/
def projectedDrop (X Y Z : t.RibbonAmbient k) (W : t.WeightModules k) [Simple W]
    (e : X.obj ⊗ Y.obj ≅ Z.obj ⊞ W)
    (h : ((t.weightPivotal k).dim W).asHom.val.hom.hom (1 : ℂ) = 0) :
    (t.ambientProjection k).obj X ⊗ (t.ambientProjection k).obj Y ≅
      (t.ambientProjection k).obj Z := by
  let f : W ⟶ (X ⊗ Y).obj := biprod.inr ≫ e.inv
  have : Mono f := by unfold f; infer_instance
  let U : t.RibbonAmbient k :=
    ⟨W, (t.weightBalancing k).ribbonObjects.prop_of_mono f (X ⊗ Y).property⟩
  have : Simple U.obj := inferInstanceAs (Simple W)
  exact projectedSplit X Y Z U e ≪≫ drop_zero _ _ (projected_zero U h)

end CatLib.WZW.DynkinType
