/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:01:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalClosing
public import CatLib.FusionCategory.Frobenius.PartialTraceEstimate
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Realizing the closing isomorphism by whiskering

The two copies of `V` sit on opposite sides of the functional. This
uses the reversed tensor product in the second factor of the Deligne
product and requires no braiding on the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct CategoryTheory.Prod NNReal
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) (V : C)
attribute [local instance 2000] RightRigidCategory.rightDual

/-- Create the strand to be closed by an evaluation row. -/
def openStrand : V ⟶ V ⊗ ((Vᘁ : C) ⊗ V) :=
  (λ_ V).inv ≫ η_ V (Vᘁ) ▷ V ≫ (α_ V (Vᘁ : C) V).hom

theorem openStrand_diagonalRow (f : V ⟶ V) :
    openStrand V ≫ V ◁ diagonalRow f ≫ (ρ_ V).hom = f := by
  calc
    _ = f ≫ (λ_ V).inv ≫ η_ V (Vᘁ) ▷ V ≫ (α_ V (Vᘁ : C) V).hom ≫
        V ◁ ε_ V (Vᘁ) ≫ (ρ_ V).hom := by
      simp only [openStrand, diagonalRow, whiskerLeft_comp, Category.assoc]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc]
    _ = f := by rw [ExactPairing.evaluation_coevaluation_assoc]; simp

local notation "U" => ((Vᘁ : C) ⊗ V)
local notation "A" => (V, mop (𝟙_ C))
local notation "Z" => (𝟙_ C, mop V)
local notation "S" => ((Uᘁ : C), mop U)

/-- Prepare two strands for a functional on the diagonal block. -/
def openPair : (V, mop V) ⟶ A ⊗ (S ⊗ Z) :=
  (openStrand V ≫ V ◁ (dualBlockIso p V).inv ≫ V ◁ (ρ_ (Uᘁ : C)).inv) ×ₘ
    (openStrand V ≫ (ρ_ (V ⊗ U)).inv).mop

def joinPair : A ⊗ Z ⟶ (V, mop V) :=
  (ρ_ V).hom ×ₘ (ρ_ V).hom.mop

theorem openPair_joinPair (f g : V ⟶ V) :
    openPair p V ≫ A ◁ ((((dualBlockIso p V).hom ≫ diagonalRow f) ×ₘ
      (diagonalRow g).mop) ▷ Z ≫ (λ_ Z).hom) ≫ joinPair V = f ×ₘ g.mop := by
  have left : (openStrand V ≫ V ◁ (dualBlockIso p V).inv ≫ V ◁ (ρ_ (Uᘁ : C)).inv) ≫
      V ◁ (((dualBlockIso p V).hom ≫ diagonalRow f) ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ≫
      (ρ_ V).hom = f := by
    calc
      _ = openStrand V ≫ V ◁ ((dualBlockIso p V).inv ≫ (dualBlockIso p V).hom ≫
          diagonalRow f) ≫ (ρ_ V).hom := by monoidal
      _ = f := by rw [Iso.inv_hom_id_assoc, openStrand_diagonalRow]
  have right : (openStrand V ≫ (ρ_ (V ⊗ U)).inv) ≫
      (V ◁ diagonalRow g ≫ (ρ_ V).hom) ▷ (𝟙_ C) ≫ (ρ_ V).hom = g := by
    calc
      _ = openStrand V ≫ V ◁ diagonalRow g ≫ (ρ_ V).hom := by monoidal
      _ = g := openStrand_diagonalRow V g
  exact congrArg₂ (fun (x y : V ⟶ V) => x ×ₘ y.mop) left right

end Rigid

@[reassoc]
theorem map_wire {D E : Type*} [Category* D] [Category* E]
    [MonoidalCategory D] [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal]
    (A Z : D) {S : D} (h : S ⟶ 𝟙_ D) :
    δ F A (S ⊗ Z) ≫ F.obj A ◁ δ F S Z ≫
      F.obj A ◁ ((F.map h ≫ η F) ▷ F.obj Z) ≫ F.obj A ◁ (λ_ (F.obj Z)).hom ≫ μ F A Z =
    F.map (A ◁ (h ▷ Z ≫ (λ_ Z).hom)) := by
  have inside : δ F S Z ≫ (F.map h ≫ η F) ▷ F.obj Z ≫ (λ_ (F.obj Z)).hom =
      F.map (h ▷ Z ≫ (λ_ Z).hom) := by
    rw [comp_whiskerRight, Category.assoc, δ_natural_left_assoc, left_unitality_hom,
      Functor.map_comp]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc (δ F S Z),
    inside, μ_natural_right, δ_μ_assoc]

universe l v
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (p : PivotalStructure C) (V : C)

local notation "J" => T.tensor.obj
local notation "U" => ((Vᘁ : C) ⊗ V)
local notation "A" => (V, mop (𝟙_ C))
local notation "Z" => (𝟙_ C, mop V)
local notation "S" => ((Uᘁ : C), mop U)
local notation "X" => pair k T U
local notation "W" => T.tensor.obj.obj (V, mop V)

/-- The fixed input morphism in the realization of `closeEquiv`. -/
def entrance : W ⟶ (J).obj A ⊗ (X ⊗ (J).obj Z) :=
  (J).map (openPair p V) ≫ δ (J) A (S ⊗ Z) ≫ (J).obj A ◁ δ (J) S Z

/-- The fixed output morphism in the realization of `closeEquiv`. -/
def exitWire : (J).obj A ⊗ ((𝟙_ E) ⊗ (J).obj Z) ⟶ W :=
  (J).obj A ◁ (λ_ ((J).obj Z)).hom ≫ μ (J) A Z ≫ (J).map (joinPair V)

/-- All dependence on the functional is concentrated in a single whiskering. -/
theorem closeEquiv_eq (R : X ⟶ 𝟙_ E) :
    closeEquiv k T p V R = entrance k T p V ≫
      (J).obj A ◁ (R ▷ (J).obj Z) ≫ exitWire k T V := by
  obtain ⟨z, rfl⟩ := (closeEquiv k T p V).symm.surjective R
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨t, rfl⟩ := (deligneHom k T V V V V).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    rw [deligneHom_tmul, closeEquiv_symm_map, entrance, exitWire, Category.assoc,
      Category.assoc, map_wire_assoc, ← Functor.map_comp, ← Functor.map_comp, openPair_joinPair]
  | add x y hx hy =>
    simp only [map_add, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
      Preadditive.add_comp]
    exact congrArg₂ (· + ·) hx hy

/-- The norm bound for closing a row depends only on the two fixed maps
and on the word assumptions, independently of the chosen row. -/
theorem closeEquiv_le {r : PivotalStructure E} {Word : E → Prop}
    (s : WordNormBounds r Word) (hW : Word W) (hA : Word ((J).obj A))
    (hZ : Word ((J).obj Z)) (hX : Word X)
    (hi : s.size (entrance k T p V) ≤ 1) (ho : s.size (exitWire k T V) ≤ 1)
    (R : X ⟶ 𝟙_ E) :
    s.size (closeEquiv k T p V R) ≤ s.size R := by
  have hz := s.tensor hX hZ
  have hu := s.tensor s.unit hZ
  have hi' := s.tensor hA hz
  have ho' := s.tensor hA hu
  have hR : s.size ((J).obj A ◁ (R ▷ (J).obj Z)) ≤ s.size R := by
    rw [← id_tensorHom, s.tensor_eq hA hA hz hu, ← tensorHom_id,
      s.tensor_eq hX s.unit hZ hZ]
    exact (mul_le_of_le_one_left (by simp) (s.id_le hA)).trans
      (mul_le_of_le_one_right (by simp) (s.id_le hZ))
  rw [closeEquiv_eq]
  refine (s.comp_le hW hi' hW _ _).trans
    ((mul_le_of_le_one_left (by simp) hi).trans ?_)
  exact (s.comp_le hi' ho' hW _ _).trans ((mul_le_of_le_one_right (by simp) ho).trans hR)

end CatLib.Frobenius.DiagonalObject
