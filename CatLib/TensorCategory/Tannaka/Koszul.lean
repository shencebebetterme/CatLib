/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:40:10 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Parity

/-! # Koszul modification of a symmetry

A monoidal parity involution on a linear symmetric category gives a second
symmetry `c′(x ⊗ y) = (−1)^(|x||y|) c(x ⊗ y)`. The associators and tensor
product are unchanged. The proof of the hexagon only uses orthogonality
of the two parity projectors and multiplicativity of parity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Parity
open CategoryTheory MonoidalCategory BraidedCategory Limits

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

private theorem decorated_hexagon {X Y Z : C} (f f' : X ⟶ X) (g : Y ⟶ Y) (h : Z ⟶ Z) :
    (((f ⊗ₘ g) ≫ (β_ X Y).hom) ▷ Z) ≫ (α_ Y X Z).hom ≫
      Y ◁ ((f' ⊗ₘ h) ≫ (β_ X Z).hom) =
    (α_ X Y Z).hom ≫ (((f ≫ f') ⊗ₘ (g ⊗ₘ h)) ≫ (β_ X (Y ⊗ Z)).hom) ≫ (α_ Y Z X).hom := by
  rw [← tensorHom_id, whiskerLeft_comp, ← id_tensorHom Y (f' ⊗ₘ h),
    ← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.assoc, ← braiding_naturality, ← Category.assoc (f ⊗ₘ g),
    tensorHom_comp_tensorHom, Category.comp_id]
  have eq : (((f ≫ f' ⊗ₘ g) ≫ (β_ X Y).hom) ⊗ₘ h) =
      ((f ≫ f' ⊗ₘ g) ⊗ₘ h) ≫ (β_ X Y).hom ▷ Z := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [eq, Category.assoc, ← hexagon_forward, associator_naturality_assoc, Category.assoc]

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C] (p : Parity C)

/-- Modify the old braiding by the sign of the odd–odd component. -/
def cross (X Y : C) : X ⊗ Y ⟶ Y ⊗ X :=
  sign k (p.app X) (p.app Y) ≫ (β_ X Y).hom

theorem cross_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ p.cross k X' Y' = p.cross k X Y ≫ (g ⊗ₘ f) := by
  rw [cross, cross, ← Category.assoc, sign_natural k _ _ _ _ f g (p.natural f) (p.natural g),
    Category.assoc, braiding_naturality, Category.assoc]

variable [NeZero (2 : k)] [MonoidalPreadditive C]

theorem cross_hexagon (X Y Z : C) :
    (α_ X Y Z).hom ≫ p.cross k X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
    p.cross k X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ p.cross k X Z := by
  simp only [cross, sign, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, decorated_hexagon,
    odd_even k _ (p.square X), even_odd k _ (p.square X), even_even k _ (p.square X),
    odd_odd k _ (p.square X), MonoidalPreadditive.zero_tensor, zero_comp, comp_zero,
    zero_add, add_zero, p.tensor]
  rw [id_tensorHom, whiskerLeft_id]

variable [MonoidalLinear k C]

theorem cross_square (X Y : C) : p.cross k X Y ≫ p.cross k Y X = 𝟙 _ := by
  have slide : (β_ X Y).hom ≫ sign k (p.app Y) (p.app X) =
      sign k (p.app X) (p.app Y) ≫ (β_ X Y).hom := by
    rw [sign_swap k (p.app Y), sign, Preadditive.comp_add, Preadditive.add_comp,
      braiding_naturality, braiding_naturality]
  rw [cross, cross, Category.assoc, ← Category.assoc (β_ X Y).hom, slide,
    Category.assoc _ (β_ X Y).hom, SymmetricCategory.symmetry, Category.comp_id,
    sign_square _ _ _ (p.square X) (p.square Y)]

/-- The Koszul crossing is an isomorphism with inverse given by interchanging variables. -/
def crossIso (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  ⟨p.cross k X Y, p.cross k Y X, p.cross_square k X Y, p.cross_square k Y X⟩

/-- The symmetric structure twisted by `p`. Use locally with `letI := p.koszul k`. -/
@[instance_reducible] def koszul : SymmetricCategory C where
  braiding := p.crossIso k
  braiding_naturality_left f Z := by
    simpa only [tensorHom_id, id_tensorHom] using! p.cross_natural k f (𝟙 Z)
  braiding_naturality_right X {_ _} f := by
    simpa only [tensorHom_id, id_tensorHom] using! p.cross_natural k (𝟙 X) f
  hexagon_forward := p.cross_hexagon k
  hexagon_reverse X Y Z := by
    have eq : α_ Z X Y ≪≫ p.crossIso k Z (X ⊗ Y) ≪≫ α_ X Y Z =
        whiskerRightIso (p.crossIso k Z X) Y ≪≫ α_ X Z Y ≪≫
          whiskerLeftIso X (p.crossIso k Z Y) := Iso.ext (p.cross_hexagon k Z X Y)
    simpa only [Iso.trans_inv, Category.assoc] using! congrArg Iso.inv eq
  symmetry := p.cross_square k

end CatLib.Parity
