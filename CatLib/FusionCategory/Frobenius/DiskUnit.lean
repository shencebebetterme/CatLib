/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:52:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPentagon

/-! # Inserting the tensor unit at an empty disk -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "T" => total (⨁ F)
local notation "P" => IndTensor.pair


open MonObj
variable (a b : Index I)
local notation "A" => part F a
local notation "B" => part F b

theorem empty_slot (ha : a.1 = 0) :
    ∃ u : A ⟶ 𝟙_ C, inclusion F a = (J).map u ≫ η[T] := by
  rcases a with ⟨n,c⟩
  change n = 0 at ha
  subst n
  refine ⟨fromPiece F 0 c.val ≫ inv (π (⨁ F) 0),?_⟩
  change (J).map (fromPiece F 0 c.val) ≫ IndAlgebra.incl (⨁ F) 0 =
    _ ≫ (J).map (π (⨁ F) 0) ≫ IndAlgebra.incl (⨁ F) 0
  rw [← Functor.map_comp_assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem drop_left {u : A ⟶ 𝟙_ C} (hu : inclusion F a = (J).map u ≫ η[T]) :
    Carries (P (inclusion F a) (inclusion F b)) (inclusion F b)
      μ[T] (u ▷ B ≫ (λ_ B).hom) := by
  have h : P η[T] (inclusion F b) ≫ μ[T] = (J).map (λ_ B).hom ≫ inclusion F b := by
    have e := congrArg (fun f => P (𝟙 (IndTensor.unit C)) (inclusion F b) ≫ f)
      (IndAlgebra.left_unit (⨁ F))
    rw [IndTensor.pair_push_assoc,Category.id_comp,Category.comp_id,IndTensor.pair_leftUnit] at e
    exact e
  unfold Carries
  rw [hu,← IndTensor.pair_pre_left_assoc,h,Functor.map_comp,Category.assoc]

theorem drop_right {u : B ⟶ 𝟙_ C} (hu : inclusion F b = (J).map u ≫ η[T]) :
    Carries (P (inclusion F a) (inclusion F b)) (inclusion F a)
      μ[T] (A ◁ u ≫ (ρ_ A).hom) := by
  have h : P (inclusion F a) η[T] ≫ μ[T] = (J).map (ρ_ A).hom ≫ inclusion F a := by
    have e := congrArg (fun f => P (inclusion F a) (𝟙 (IndTensor.unit C)) ≫ f)
      (IndAlgebra.right_unit (⨁ F))
    rw [IndTensor.pair_push_assoc,Category.id_comp,Category.comp_id,IndTensor.pair_rightUnit] at e
    exact e
  unfold Carries
  rw [hu,← IndTensor.pair_pre_right_assoc,h,Functor.map_comp,Category.assoc]

end CatLib.Frobenius.Disk
