/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:56:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityDimension
public import CatLib.FusionCategory.Frobenius.LocalBlockDimensions

/-! # Frobenius–Perron dimensions on the full exchange corner -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange.Full
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {D : Cut ℂ A}
local notation "L" => LinearTensorProduct ℂ A A
local notation "P" => Pair D

open BlockMorita LocalBlock LocalTrace
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive
variable {U V J : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Simple J] (hj : block u v J)

local notation "C" => Block u u
local notation "R" => Block v v

scoped instance retract (u : Retract U (𝟙_ A)) : (block u u).IsStableUnderRetracts where
  of_retract r h := block_of_retract u u r h

scoped instance mul (u : Retract U (𝟙_ A)) :
    ObjectProperty.TensorLE (block u u) (block u u) (block u u) where
  prop_tensor _ _ x y := tensor_mem_block u u x.1 y.2

omit [Simple V] [Simple J] in
theorem data (hj : block u v J) : OrbitData u v J (block u u) :=
  ⟨hj,le_rfl,⟨unit_row ℂ u,(columnUnit ℂ u).property⟩,
    tensor_mem_block u u hj.1 (LocalBlock.dual_column u hj.1),
    fun h => ⟨dual_row u h.2,LocalBlock.dual_column u h.1⟩⟩

local notation "d" => data hj
local notation "B" => Admissible.Total (OrbitData.admissible (data hj))
local notation "I" => Admissible.incl (OrbitData.admissible (data hj))
local notation "H" => Pair (OrbitData.cut (data hj))
local notation "G" => Admissible.grading (OrbitData.admissible (data hj))
local notation "M" => orbit (block u u) J
local notation "F" => rightOrbit (Jᘁ : A) (orbit (block u u) J)

include hj in
theorem entire {K : A} (h : block u v K) : M K := by
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J).some
  exact (orbit_iff hj h.2 (HasRightDual.exact (X := J)) (reversePairing s) (d).mem).mpr
    (tensor_mem_block u u h.1 (LocalBlock.dual_column u hj.1))

include hj in
theorem other {Z : A} (h : block v v Z) : F Z := by
  let K : Block u v := ⟨J,hj⟩
  let : Simple K.obj := inferInstanceAs (Simple J)
  let := LocalBlock.simple u v K
  let e := (rowIso v v ⟨Z,h⟩).symm
  let a := (Retract.ofIso e).trans ((unitSummand K).map (tensorRight Z))
  exact ⟨J ⊗ Z,entire hj (tensor_mem_block u v hj.1 h.2),⟨a.trans (Retract.ofIso (α_ _ _ _))⟩⟩

def both (X : C) (Y : R) : H :=
  ⟨false,⟨X.obj,Y.obj⟩,X.property,other hj Y.property⟩

def bothIso {X X' : C} {Y Y' : R} (a : X.obj ≅ X'.obj) (b : Y.obj ≅ Y'.obj) :
    both hj X Y ≅ both hj X' Y' :=
  Pair.iso rfl (LinearTensorProduct.pureIso a b)

def left : C ⥤ H where
  obj X := both hj X (𝟙_ R)
  map f := Pair.lift rfl (f.hom ⊗ₜ[ℂ] 𝟙 V)
  map_id _ := rfl
  map_comp f g := by
    apply Pair.ext
    change (f.hom ≫ g.hom) ⊗ₜ[ℂ] 𝟙 V = (f.hom ≫ g.hom) ⊗ₜ[ℂ] (𝟙 V ≫ 𝟙 V)
    rw [Category.id_comp]

def right : R ⥤ H where
  obj X := both hj (𝟙_ C) X
  map f := Pair.lift rfl (𝟙 U ⊗ₜ[ℂ] f.hom)
  map_id _ := rfl
  map_comp f g := by
    apply Pair.ext
    change 𝟙 U ⊗ₜ[ℂ] (f.hom ≫ g.hom) = (𝟙 U ≫ 𝟙 U) ⊗ₜ[ℂ] (f.hom ≫ g.hom)
    rw [Category.id_comp]

instance : (left hj).Additive where
  map_add := by
    intro X Y f g
    exact Pair.ext (TensorProduct.add_tmul f.hom g.hom (𝟙 V))

instance : (right hj).Additive where
  map_add := by
    intro X Y f g
    exact Pair.ext (TensorProduct.tmul_add (𝟙 U) f.hom g.hom)

theorem both_fp (X : C) (Y : R) :
    fusionFPDim ℂ ((I).obj (both hj X Y)) = fusionFPDim ℂ X * fusionFPDim ℂ Y := by
  let l := left hj ⋙ I
  let r := right hj ⋙ I
  let et (X Z : C) : l.obj (X ⊗ Z) ≅ l.obj X ⊗ l.obj Z :=
    (I).mapIso (Pair.iso (Y := (left hj).obj X ⊗ (left hj).obj Z) rfl (LinearTensorProduct.pureIso (Iso.refl (X.obj ⊗ Z.obj))
      (rowIso v v (𝟙_ R)).symm)) ≪≫ (Functor.Monoidal.μIso I _ _).symm
  let ft (Y Z : R) : r.obj (Y ⊗ Z) ≅ r.obj Y ⊗ r.obj Z :=
    (I).mapIso (Pair.iso (Y := (right hj).obj Y ⊗ (right hj).obj Z) rfl (LinearTensorProduct.pureIso (rowIso u u (𝟙_ C)).symm
      (Iso.refl (Y.obj ⊗ Z.obj)))) ≪≫ (Functor.Monoidal.μIso I _ _).symm
  let p : (I).obj (both hj X Y) ≅ l.obj X ⊗ r.obj Y :=
    (I).mapIso (Pair.iso (Y := (left hj).obj X ⊗ (right hj).obj Y) rfl (LinearTensorProduct.pureIso
      (columnIso u ⟨X.obj,X.property.2⟩).symm (rowIso v v Y).symm)) ≪≫
        (Functor.Monoidal.μIso I _ _).symm
  rw [fusionFPDim_iso ℂ p,fusionFPDim_tensor,
    fusionFPDim_map ℂ l et (Functor.Monoidal.εIso I).symm,
    fusionFPDim_map ℂ r ft (Functor.Monoidal.εIso I).symm]

theorem odd_fp :
    fusionFPDim ℂ ((I).obj (d).odd) = fusionFPDim ℂ (blockEnd hj) := by
  let K : Block u v := ⟨J,hj⟩
  let X := blockTensor u u K (opposite K)
  let Y := blockTensor v v (opposite K) K
  let e : (I).obj (d).odd ⊗ (I).obj (d).odd ≅ (I).obj (both hj X Y) :=
    Functor.Monoidal.μIso I (d).odd (d).odd
  have a : fusionFPDim ℂ ((I).obj (d).odd) ^ 2 = fusionFPDim ℂ X ^ 2 := by
    rw [pow_two,← fusionFPDim_tensor,fusionFPDim_iso ℂ e,both_fp,← Local.rectangular_fpDim K
      (opposite K),pow_two]
  exact (sq_eq_sq₀ ((Local.regular_vector B).nonneg (IsMultifusionCategory.semisimple (k := ℂ) ((I).obj (d).odd)))
    ((Local.regular_vector C).nonneg (IsMultifusionCategory.semisimple (k := ℂ) X))).mp a

end CatLib.Frobenius.Exchange.Full
