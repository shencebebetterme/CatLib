/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:32:09 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FormalMonoidal
public import CatLib.CategoryTheory.Monoidal.SaavedraUnit

/-! # Completing a formal associator by unit cancellation

The object, bifunctor and multiplication on the unit can be kept fixed.
Cancellability depends only on the bifunctor. The two induced unitors for
the new associator therefore satisfy the triangle, and reducing their
defining equations recovers the original unitors.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.FormalAssociator
open CategoryTheory MonoidalCategory FormalSeries TensorReassociation
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    (x : FormalAssociator C)

def reassociation : TensorReassociation (FormalSeries C) where
  tensor X Y := X ⊗ Y
  map f g := f ⊗ₘ g
  map_id := id_tensorHom_id
  map_comp := tensorHom_comp_tensorHom
  α X Y Z := (x.iso X Y Z).hom
  naturality := x.natural

instance : x.reassociation.Coherent where
  iso X Y Z := inferInstanceAs (IsIso (x.iso X Y Z).hom)
  pent Z W X Y := by
    simpa only [TensorReassociation.right, TensorReassociation.left, reassociation,
      tensorHom_id, id_tensorHom] using x.pentagon W X Y Z

/-- Original unit multiplication, independent of the choice of associator. -/
def unit : x.reassociation.Saavedra (𝟙_ (FormalSeries C)) :=
  Saavedra.ofUnitors
    (NatIso.ofComponents (fun X => λ_ X) (by
      intro X Y f
      change (𝟙 (𝟙_ _) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f
      rw [id_tensorHom, leftUnitor_naturality]))
    (NatIso.ofComponents (fun X => ρ_ X) (by
      intro X Y f
      change (f ⊗ₘ 𝟙 (𝟙_ _)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f
      rw [tensorHom_id, rightUnitor_naturality]))

def left (X : FormalSeries C) : 𝟙_ _ ⊗ X ≅ X := x.unit.toLR.left.app X
def right (X : FormalSeries C) : X ⊗ 𝟙_ _ ≅ X := x.unit.toLR.right.app X

theorem left_eq (X : FormalSeries C) :
    (x.iso (𝟙_ _) (𝟙_ _) X).hom ≫ 𝟙_ _ ◁ (x.left X).hom = (λ_ (𝟙_ _)).hom ▷ X := by
  have h := x.reassociation.unitLeft_eq Coherent.iso x.unit.mul x.unit.left X
  simp only [TensorReassociation.left, TensorReassociation.right, reassociation,
    id_tensorHom, tensorHom_id] at h
  exact h

theorem right_eq (X : FormalSeries C) :
    (x.right X).hom ▷ 𝟙_ _ = (x.iso X (𝟙_ _) (𝟙_ _)).hom ≫ X ◁ (λ_ (𝟙_ _)).hom := by
  have h := x.reassociation.unitRight_eq Coherent.iso x.unit.mul x.unit.right X
  simp only [TensorReassociation.left, TensorReassociation.right, reassociation,
    id_tensorHom, tensorHom_id] at h
  exact h

theorem left_zero (X : FormalSeries C) :
    coeff (x.left X).hom 0 = (λ_ X.obj).hom := by
  have h := congrArg (fun f => coeff f 0) (x.left_eq X)
  simp only [coeff_comp_zero, coeff_whiskerLeft, coeff_whiskerRight, x.reduces,
    obj_unit, unitors_equal] at h
  have e : 𝟙_ C ◁ coeff (x.left X).hom 0 = 𝟙_ C ◁ (λ_ X.obj).hom :=
    (cancel_epi (α_ (𝟙_ C) (𝟙_ C) X.obj).hom).mp (h.trans (triangle _ _).symm)
  apply (cancel_epi (λ_ (𝟙_ C ⊗ X.obj)).hom).mp
  rw [← leftUnitor_naturality, ← leftUnitor_naturality, e]

theorem right_zero (X : FormalSeries C) :
    coeff (x.right X).hom 0 = (ρ_ X.obj).hom := by
  have h := congrArg (fun f => coeff f 0) (x.right_eq X)
  simp only [coeff_comp_zero, coeff_whiskerLeft, coeff_whiskerRight, x.reduces,
    obj_unit, leftUnitor_hom, coeff_constant, const, ite_true] at h
  have e : coeff (x.right X).hom 0 ▷ 𝟙_ C = (ρ_ X.obj).hom ▷ 𝟙_ C :=
    h.trans (triangle _ _)
  apply (cancel_epi (ρ_ (X.obj ⊗ 𝟙_ C)).hom).mp
  rw [← rightUnitor_naturality, ← rightUnitor_naturality, e]

/-- An arbitrary formal solution of the pentagon admits compatible
unitors reducing to the original ones. No rigidity or field is needed. -/
def withUnit : FormalMonoidal C where
  toFormalAssociator := x
  left := x.left
  right := x.right
  left_zero := x.left_zero
  right_zero := x.right_zero
  left_natural {X Y} f := by
    have h := x.unit.toLR.left.hom.naturality f
    change (𝟙 (𝟙_ _) ⊗ₘ f) ≫ (x.left Y).hom = (x.left X).hom ≫ f at h
    rwa [id_tensorHom] at h
  right_natural {X Y} f := by
    have h := x.unit.toLR.right.hom.naturality f
    change (f ⊗ₘ 𝟙 (𝟙_ _)) ≫ (x.right Y).hom = (x.right X).hom ≫ f at h
    rwa [tensorHom_id] at h
  triangle X Y := by
    have h := x.unit.toLR.triangle X Y
    simp only [TensorReassociation.left, TensorReassociation.right, reassociation,
      id_tensorHom, tensorHom_id] at h
    exact h

@[simp] theorem withUnit_toFormalAssociator : x.withUnit.toFormalAssociator = x := rfl

end CatLib.DavydovYetter.FormalAssociator
