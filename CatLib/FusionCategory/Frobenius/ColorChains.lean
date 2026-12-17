/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:37:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarMap
public import CatLib.FusionCategory.Frobenius.IndDilation
public import CatLib.FusionCategory.Frobenius.ColorHomology
public import CatLib.FusionCategory.Frobenius.IndBar

/-! # Color decomposition on chains and homology of the braid algebra

For every representable source and every tensor power, finite points are
spanned by homogeneous ones. Tensor products add contents. The chain maps
obtained from the algebra dilations therefore split homology in all degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory Limits BraidCoinvariants BraidCoinvariants.IndAlgebra
open Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {I : Type} {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

def onPoints {X : Ind C} (f : I → (X ⟶ X)) (U : C) :
    I → Module.End ℂ ((J).obj U ⟶ X) :=
  fun i => Linear.rightComp ℂ _ (f i)

theorem spans_tensor {X Y : Ind C} (f : I → (X ⟶ X)) (g : I → (Y ⟶ Y))
    (hf : ∀ U, Spans (onPoints f U)) (hg : ∀ V, Spans (onPoints g V)) (S : C) :
    Spans (onPoints (fun i => f i ⊗ₘ g i) S) := by
  refine top_unique ?_
  intro z _
  obtain ⟨U,V,x,y,w,rfl⟩ := IndTensor.exists_pair (X := X) (Y := Y) (S := S) z
  let v := (J).map w ≫ IndTensor.pair (𝟙 ((J).obj U)) (𝟙 ((J).obj V))
  have eq : (J).map w ≫ IndTensor.pair x y = v ≫ (x ⊗ₘ y) := by
    change _ = (_ ≫ _) ≫ IndTensor.push x y
    rw [Category.assoc, IndTensor.pair_push, Category.id_comp, Category.id_comp]
  obtain ⟨s,hs⟩ := sum_project _ (hf U) x
  obtain ⟨t,ht⟩ := sum_project _ (hg V) y
  rw [eq, ← hs, ← ht, CategoryTheory.sum_tensor, Preadditive.comp_sum]
  apply Submodule.sum_mem
  intro c _
  rw [CategoryTheory.tensor_sum, Preadditive.comp_sum]
  apply Submodule.sum_mem
  intro d _
  apply (le_iSup _ (c+d) : space _ (c+d) ≤ _)
  intro i
  let a := project _ (hf U) c x
  let b := project _ (hg V) d y
  have ha : a ≫ f i = (2 : ℂ) ^ c i • a := project_mem _ (hf U) c x i
  have hb : b ≫ g i = (2 : ℂ) ^ d i • b := project_mem _ (hg V) d y i
  change (v ≫ (a ⊗ₘ b)) ≫ (f i ⊗ₘ g i) = (2 : ℂ) ^ (c+d) i • (v ≫ (a ⊗ₘ b))
  rw [Category.assoc, tensorHom_comp_tensorHom, ha, hb, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, ← MonoidalCategory.tensorHom_def,
    Pi.add_apply, pow_add, mul_smul]

variable [Fintype I] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)
local notation "P" => Bimod.regular (Mon.mk (total (⨁ F)))

theorem spans_columns (U : C) : Spans (onPoints (scale F) U) := by
  refine top_unique ?_
  intro z _
  obtain ⟨x,rfl⟩ := (columnsEquiv Q U).surjective z
  obtain ⟨s,hs⟩ := (columnGrading F U).finite x
  rw [← hs, map_sum]
  apply Submodule.sum_mem
  intro c _
  apply (le_iSup _ c : space _ c ≤ _)
  exact fun i => scale_column F i (projectColumn_hasContent F U c x)

theorem spans_word (n : ℕ) (U : C) :
    Spans (onPoints (fun i => Bar.mapWord (scale F i) n) U) := by
  induction n generalizing U with
  | zero => exact spans_columns F U
  | succ n ih =>
    exact spans_tensor (fun i => Bar.mapWord (scale F i) n) (scale F) ih (spans_columns F) U

variable (p : PivotalStructure C)
local notation "K" => indComplex p (total (⨁ F))

def onChains (i : I) : K ⟶ K :=
  Bar.mapChains (scale F i) (scale_mul F i) (indRotation p)

def onHomology (n : ℕ) (i : I) : Module.End ℂ ((K).homology n) :=
  (HomologicalComplex.homologyMap (onChains F p i) n).hom

theorem spans_homology_all (n : ℕ) : Spans (onHomology F p n) :=
  spans_chain_homology (onChains F p) n (spans_word F n (𝟙_ C))

end CatLib.Frobenius.ColoredBraid.Dilation
