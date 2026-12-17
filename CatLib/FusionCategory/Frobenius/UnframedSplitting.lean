/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:29:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TurnCorrection
public import CatLib.FusionCategory.Frobenius.OperatorWeights

/-! # From ordinary interval braids to all categorical turns -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary FusionCenter
namespace Slots
variable {J : Type*} {D : J → C} (t : BraidingTwist C) (Y : C)

inductive Plain (D : J → C) : (l : List J) → (obj D l ⟶ obj D l) → Prop where
  | interval (u v z : List J) : Plain D (u ++ (v ++ z)) (unframed t D u v z)

def plainFamily (D : J → C) (l : List J) (Y : C) :
    Set (Module.End ℂ (Module.Dual ℂ (𝟙_ C ⟶ obj D l ⊗ Y))) :=
  {f | ∃ g, Plain t D l g ∧ f = (column (g ▷ Y)).dualMap}

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {S T : Set (Module.End ℂ V)}

private theorem stable (P : Submodule ℂ V) (h : Preserved S P) (scale : Scales T S P)
    (hs : ∀ f ∈ S, Function.Bijective f) (ht : ∀ f ∈ T, Function.Bijective f) :
    Preserved T P := by
  intro f hf x
  obtain ⟨g,hg,c,hc,eq⟩ := scale f hf
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (hs g hg).surjective (c⁻¹ • f x)
    have hp : y ∈ P := (h g hg _).mp (hy.symm ▸ P.smul_mem c⁻¹ hx)
    have e : f y = f x := by rw [eq y hp,hy,smul_inv_smul₀ hc]
    rwa [← (ht f hf).injective e]
  · intro hx
    rw [eq x hx]
    exact P.smul_mem c ((h g hg _).mpr hx)

private theorem range_mem (f p : Module.End ℂ V) (b : Function.Bijective f)
    (e : ∀ x, f (p x) = p (f x)) (x : V) :
    f x ∈ LinearMap.range p ↔ x ∈ LinearMap.range p := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := b.surjective y
    exact ⟨z,b.injective ((e z).trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨f y,(e y).symm⟩

end

theorem compare_dual (u v z : List J) {f} (h : Axis t D (u ++ (v ++ z)) f) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ LinearMap.range (column (f ▷ Y)).dualMap,
      (column (unframed t D u v z ▷ Y)).dualMap x = c • (column (turn D t u v z ▷ Y)).dualMap x := by
  obtain ⟨e,c,hc,eq⟩ := compare t u v z h
  refine ⟨c,hc,?_⟩
  rintro _ ⟨x,rfl⟩
  ext y
  change x ((y ≫ unframed t D u v z ▷ Y) ≫ f ▷ Y) =
    c • x ((y ≫ turn D t u v z ▷ Y) ≫ f ▷ Y)
  rw [Category.assoc,Category.assoc,← comp_whiskerRight,← comp_whiskerRight,e,eq,
    MonoidalLinear.smul_whiskerRight,Linear.comp_smul,map_smul]

theorem of_plain (l : List J) (ss : SplitFamily (plainFamily t D l Y)) :
    SplitFamily (family D t l Y) := by
  refine ss.of_weights (fun _ hf => bijective t Y hf) ?_
  intro M hm
  refine cover t Y l M ?_
  intro f hf
  have h : Preserved (family D t l Y) (LinearMap.range (column (f ▷ Y)).dualMap) := by
    rintro _ ⟨g,hg,rfl⟩
    apply range_mem _ _ (bijective t Y (D := D) (l := l) ⟨g,hg,rfl⟩)
    cases hg with
    | interval u v z =>
      intro x
      ext y
      change x ((y ≫ turn D t u v z ▷ Y) ≫ f ▷ Y) =
        x ((y ≫ f ▷ Y) ≫ turn D t u v z ▷ Y)
      rw [Category.assoc,Category.assoc,← comp_whiskerRight,← comp_whiskerRight,
        (compare t u v z hf).1]
  have scales : Scales (plainFamily t D l Y) (family D t l Y) (LinearMap.range (column (f ▷ Y)).dualMap) := by
    rintro _ ⟨g,hg,rfl⟩
    cases hg with
    | interval u v z => exact ⟨_,⟨_,.interval u v z,rfl⟩,compare_dual t Y u v z hf⟩
  refine hm _ h (stable _ h scales (fun _ h' => bijective t Y h') ?_) ?_ scales
  · rintro _ ⟨g,hg,rfl⟩
    cases hg
    exact column_bijective _
  · rintro _ ⟨g,hg,rfl⟩
    cases hg with
    | interval u v z =>
      obtain ⟨c,hc,eq⟩ := compare_dual t Y u v z hf
      refine ⟨_,⟨_,.interval u v z,rfl⟩,c⁻¹,inv_ne_zero hc,fun x hx => ?_⟩
      rw [eq x hx,inv_smul_smul₀ hc]

end Slots
end CatLib.Frobenius.Disk
