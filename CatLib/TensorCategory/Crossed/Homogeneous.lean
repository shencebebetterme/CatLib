/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:05:23 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Basic

/-! # Untwisting a homogeneous crossing

Given `X` of degree `g`, an identification `u : T g Y ≅ Y` turns the crossed
braiding into a map `X ⊗ Y ≅ Y ⊗ X`. The two crossed hexagons become ordinary
hexagons whenever the identifications respect the relevant tensor or group law.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace CatLib.CrossedBraiding
open CategoricalGroupAction

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  {γ : FusionGrading k C G} (B : CrossedBraiding γ)


variable {g h : G} {X X' Y Y' Z : C}

/-- Untwist the target of `B.cross hx Y` using `u : T g Y ≅ Y`. -/
def withIso (hx : γ.component k C g X) (u : (act C g).obj Y ≅ Y) : X ⊗ Y ≅ Y ⊗ X :=
  B.cross hx Y ≪≫ (u ⊗ᵢ Iso.refl X)

@[simp] theorem withIso_hom (hx : γ.component k C g X) (u : (act C g).obj Y ≅ Y) :
    (B.withIso hx u).hom = (B.cross hx Y).hom ≫ u.hom ▷ X := by
  simp [withIso]

@[reassoc] theorem withIso_left (hx : γ.component k C g X) (hx' : γ.component k C g X')
    (f : X ⟶ X') (u : (act C g).obj Y ≅ Y) :
    f ▷ Y ≫ (B.withIso hx' u).hom = (B.withIso hx u).hom ≫ Y ◁ f := by
  rw [withIso_hom, withIso_hom, B.naturality_left_assoc hx hx', whisker_exchange, Category.assoc]

@[reassoc] theorem withIso_right (hx : γ.component k C g X) (u : (act C g).obj Y ≅ Y)
    (v : (act C g).obj Y' ≅ Y') (f : Y ⟶ Y') (hf : u.hom ≫ f = (act C g).map f ≫ v.hom) :
    X ◁ f ≫ (B.withIso hx v).hom = (B.withIso hx u).hom ≫ f ▷ X := by
  rw [withIso_hom, withIso_hom, B.naturality_right_assoc, Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, hf]

/-- The first ordinary hexagon follows from the tensor compatibility
`w.hom = δ (act C g) Y Z ≫ (u.hom ⊗ₘ v.hom)`. -/
theorem withIso_forward (hx : γ.component k C g X) (u : (act C g).obj Y ≅ Y)
    (v : (act C g).obj Z ≅ Z) (w : (act C g).obj (Y ⊗ Z) ≅ Y ⊗ Z)
    (hw : w.hom = δ (act C g) Y Z ≫ (u.hom ⊗ₘ v.hom)) :
    (α_ X Y Z).hom ≫ (B.withIso hx w).hom ≫ (α_ Y Z X).hom =
      (B.withIso hx u).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (B.withIso hx v).hom := by
  have hα := associator_naturality u.hom v.hom (𝟙 X)
  simp only [tensorHom_id] at hα
  rw [withIso_hom, withIso_hom, withIso_hom, hw, comp_whiskerRight, Category.assoc,
    Category.assoc, hα, B.hexagon_forward_assoc]
  simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_left_assoc]

/-- The second ordinary hexagon follows from the compatibility of `u,v,w`
with `T g (T h Z) ≅ T (g*h) Z`. -/
theorem withIso_reverse (hx : γ.component k C g X) (hy : γ.component k C h Y)
    (u : (act C g).obj Z ≅ Z) (v : (act C h).obj Z ≅ Z) (w : (act C (g*h)).obj Z ≅ Z)
    (hw : (act C g).map v.hom ≫ u.hom = (mulIso C g h).hom.app Z ≫ w.hom) :
    (α_ X Y Z).inv ≫ (B.withIso (γ.tensor_support hx hy) w).hom ≫ (α_ Z X Y).inv =
      X ◁ (B.withIso hy v).hom ≫ (α_ X Z Y).inv ≫ (B.withIso hx u).hom ▷ Y := by
  have eq : w.hom = (mulIso C g h).inv.app Z ≫ (act C g).map v.hom ≫ u.hom := by
    rw [hw, Iso.inv_hom_id_app_assoc]
  rw [withIso_hom, withIso_hom, withIso_hom, eq, comp_whiskerRight, Category.assoc,
    Category.assoc, associator_inv_naturality_left]
  erw [B.hexagon_reverse_assoc hx hy]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← B.naturality_right, comp_whiskerRight, Category.assoc]

/-- Equivariance of the untwisted crossing for homogeneous `X`. Translation
changes the degree from `g` to `h * g * h⁻¹`. -/
theorem withIso_translate (hx : γ.component k C g X) (Y : EquivariantObject G C) (h : G) :
    μ (act C h) X Y.obj ≫ (act C h).map (B.withIso hx (Y.u g)).hom ≫
        δ (act C h) Y.obj X ≫ (Y.u h).hom ▷ (act C h).obj X =
      (act C h).obj X ◁ (Y.u h).hom ≫
        (B.withIso (B.translate h hx) (Y.u (h * g * h⁻¹))).hom := by
  simp only [withIso_hom, Functor.map_comp, Category.assoc]
  rw [B.naturality_right_assoc (B.translate h hx), ← B.equivariance h hx, Category.assoc,
    Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, conjugationIso_u]
  rw [← tensorHom_id, ← δ_natural_assoc, (act C h).map_id, tensorHom_id, ← comp_whiskerRight]

end CatLib.CrossedBraiding
