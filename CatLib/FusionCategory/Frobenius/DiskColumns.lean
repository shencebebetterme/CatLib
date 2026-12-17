/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:36:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPieces

/-! # The ordinary-column test on separate finite pieces -/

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



theorem pair_assembled {A B : C} {X Y : Ind C} (u : 𝟙_ C ⟶ A) (v : 𝟙_ C ⟶ B)
    (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    Hochschild.pair ((J).map u ≫ x) ((J).map v ≫ y) =
    (J).map (Hochschild.pair u v) ≫ P x y := by
  rw [IndTensor.invariant_pair,← IndTensor.pair_pre,Hochschild.pair,
    Functor.map_comp,Category.assoc]

abbrev put (a : Index I) (v : 𝟙_ C ⟶ part F a) : 𝟙_ (Ind C) ⟶ T :=
  (J).map v ≫ inclusion F a

theorem put_pair (a b d e : Index I)
    (u : 𝟙_ C ⟶ part F a) (v : 𝟙_ C ⟶ part F b)
    (w : 𝟙_ C ⟶ part F d) (z : 𝟙_ C ⟶ part F e) :
    Hochschild.pair (Hochschild.pair (Hochschild.pair (put F a u) (put F b v))
      (put F d w)) (put F e z) =
    putFour F a b d e (Hochschild.pair (Hochschild.pair (Hochschild.pair u v) w) z) := by
  unfold put
  rw [pair_assembled,pair_assembled,pair_assembled]

section
variable {X Y : Ind C}

private theorem pair_add_left (x y : 𝟙_ (Ind C) ⟶ X) (z : 𝟙_ (Ind C) ⟶ Y) :
    Hochschild.pair (x + y) z = Hochschild.pair x z + Hochschild.pair y z := by
  rw [Hochschild.pair,MonoidalPreadditive.add_tensor,Preadditive.comp_add]
  rfl

private theorem pair_add_right (x : 𝟙_ (Ind C) ⟶ X) (y z : 𝟙_ (Ind C) ⟶ Y) :
    Hochschild.pair x (y + z) = Hochschild.pair x y + Hochschild.pair x z := by
  rw [Hochschild.pair,MonoidalPreadditive.tensor_add,Preadditive.comp_add]
  rfl

private theorem pair_smul_left (t : ℂ) (x : 𝟙_ (Ind C) ⟶ X) (z : 𝟙_ (Ind C) ⟶ Y) :
    Hochschild.pair (t • x) z = t • Hochschild.pair x z := by
  simp only [Hochschild.pair,MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul]

private theorem pair_smul_right (t : ℂ) (x : 𝟙_ (Ind C) ⟶ X) (z : 𝟙_ (Ind C) ⟶ Y) :
    Hochschild.pair x (t • z) = t • Hochschild.pair x z := by
  simp only [Hochschild.pair,MonoidalCategory.tensorHom_def,MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul]

end

private theorem put_test (f : (𝟙_ (Ind C) ⟶ T) → ℂ)
    (add : ∀ a b, f (a+b) = f a + f b) (sm : ∀ (t : ℂ) a, f (t • a) = t • f a)
    (h : ∀ a u, f (put F a u) = 0) (v) : f v = 0 := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  let ξ : Module.Dual ℂ ((J).obj (𝟙_ C) ⟶ T) := ⟨⟨f,add⟩,sm⟩
  exact DFunLike.congr_fun (test (joint_parts F) ξ h) v

local notation "col" => Hochschild.pair

/-- The ordinary-column condition on finite multiplicity spaces. -/
def SeparateZero (u : FieldFour F) : Prop :=
  ∀ (a b d e : Index I) (v : 𝟙_ C ⟶ part F a) (w : 𝟙_ C ⟶ part F b)
    (y : 𝟙_ C ⟶ part F d) (z : 𝟙_ C ⟶ part F e),
    u a b d e (col (col (col v w) y) z) = 0

theorem test_separate (u : FieldFour F) (hu : SeparateZero F u)
    (ξ : Module.Dual ℂ (Hochschild.ChainsThree T))
    (hξ : ∀ a b d e v, ξ (putFour F a b d e v) = u a b d e v)
    (a b d e : 𝟙_ (Ind C) ⟶ T) : ξ (col (col (col a b) d) e) = 0 := by
  refine put_test F (fun x => ξ (col (col (col x b) d) e)) ?_ ?_ ?_ a
  · intros; simp only [pair_add_left,map_add]
  · intros; simp only [pair_smul_left,map_smul]
  intro A v
  refine put_test F (fun x => ξ (col (col (col (put F A v) x) d) e)) ?_ ?_ ?_ b
  · intros; simp only [pair_add_left,pair_add_right,map_add]
  · intros; simp only [pair_smul_left,pair_smul_right,map_smul]
  intro B w
  refine put_test F (fun x => ξ (col (col (col (put F A v) (put F B w)) x) e)) ?_ ?_ ?_ d
  · intros; simp only [pair_add_left,pair_add_right,map_add]
  · intros; simp only [pair_smul_left,pair_smul_right,map_smul]
  intro D y
  refine put_test F (fun x => ξ (col (col (col (put F A v) (put F B w)) (put F D y)) x)) ?_ ?_ ?_ e
  · intros; simp only [pair_add_right,map_add]
  · intros; simp only [pair_smul_right,map_smul]
  intro E z
  rw [put_pair,hξ]
  exact hu _ _ _ _ _ _ _ _

end CatLib.Frobenius.Disk
