/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:54:59 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldTensor
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # The monoidal category over the field of definition -/

@[expose] public section
noncomputable section
namespace CatLib.AlgebraicTensorCoordinates.DefinedOver
open CategoryTheory MonoidalCategory MonoidalPreadditive Semisimple AlgebraicFrame
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C] [MultifusionCategory k C]
    {K : IntermediateField ℚ k} {P : AlgebraicTensorCoordinates k C} (h : P.DefinedOver K)
include h

theorem left_hom (A : Framed K C) :
    (h.tensor h.tensorUnit A).frame.DefinedOver A.frame K (λ_ A.obj).hom := by
  have eq : ∑ i, ((𝟙_ C) ◁ (A.frame.π i)) ≫ (λ_ (A.frame.label i).rep).hom ≫ A.frame.ι i =
      (λ_ A.obj).hom := by
    simp_rw [← Category.assoc, leftUnitor_naturality, Category.assoc]
    rw [← Preadditive.comp_sum, total, Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => ?_
  rw [← id_tensorHom]
  exact (h.tensorHom h.unit (A.rational.projection i)).comp ((h.left _).1.comp (A.rational.inclusion i))

theorem left_inv (A : Framed K C) :
    A.frame.DefinedOver (h.tensor h.tensorUnit A).frame K (λ_ A.obj).inv := by
  have eq : ∑ i, A.frame.π i ≫ (λ_ (A.frame.label i).rep).inv ≫ ((𝟙_ C) ◁ (A.frame.ι i)) =
      (λ_ A.obj).inv := by
    simp_rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← whiskerLeft_comp]
    rw [← Preadditive.comp_sum, ← whiskerLeft_sum, total, whiskerLeft_id, Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => ?_
  rw [← id_tensorHom]
  exact (A.rational.projection i).comp ((h.left _).2.comp (h.tensorHom h.unit (A.rational.inclusion i)))

theorem right_hom (A : Framed K C) :
    (h.tensor A h.tensorUnit).frame.DefinedOver A.frame K (ρ_ A.obj).hom := by
  have eq : ∑ i, ((A.frame.π i) ▷ (𝟙_ C)) ≫ (ρ_ (A.frame.label i).rep).hom ≫ A.frame.ι i =
      (ρ_ A.obj).hom := by
    simp_rw [← Category.assoc, rightUnitor_naturality, Category.assoc]
    rw [← Preadditive.comp_sum, total, Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => ?_
  rw [← tensorHom_id]
  exact (h.tensorHom (A.rational.projection i) h.unit).comp ((h.right _).1.comp (A.rational.inclusion i))

theorem right_inv (A : Framed K C) :
    A.frame.DefinedOver (h.tensor A h.tensorUnit).frame K (ρ_ A.obj).inv := by
  have eq : ∑ i, A.frame.π i ≫ (ρ_ (A.frame.label i).rep).inv ≫ ((A.frame.ι i) ▷ (𝟙_ C)) =
      (ρ_ A.obj).inv := by
    simp_rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← comp_whiskerRight]
    rw [← Preadditive.comp_sum, ← sum_whiskerRight, total, id_whiskerRight, Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => ?_
  rw [← tensorHom_id]
  exact (A.rational.projection i).comp ((h.right _).2.comp (h.tensorHom (A.rational.inclusion i) h.unit))

/-- Witness that an isomorphism is defined over the ground field. -/
def iso {A B : Framed K C} (e : A.obj ≅ B.obj)
    (f : A.frame.DefinedOver B.frame K e.hom) (g : B.frame.DefinedOver A.frame K e.inv) :
    A ≅ B where
  hom := ⟨_,f⟩
  inv := ⟨_,g⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The original tensor operations with their domains restricted to
matrices over the ground field. -/
@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (Framed K C) where
  tensorObj := h.tensor
  tensorUnit := h.tensorUnit
  whiskerLeft A _ _ f := ⟨A.obj ◁ f.val, by
    rw [← id_tensorHom]
    exact h.tensorHom A.rational f.property⟩
  whiskerRight f B := ⟨f.val ▷ B.obj, by
    rw [← tensorHom_id]
    exact h.tensorHom f.property B.rational⟩
  tensorHom f g := ⟨f.val ⊗ₘ g.val, h.tensorHom f.property g.property⟩
  associator A B E := iso _ (h.assoc_hom A B E) (h.assoc_inv A B E)
  leftUnitor A := iso _ (h.left_hom A) (h.left_inv A)
  rightUnitor A := iso _ (h.right_hom A) (h.right_inv A)

/-- Forgetting frames preserves the tensor operations strictly. -/
def inducingData : letI := h.monoidalStruct
    Monoidal.InducingFunctorData (Framed.forget K C) := by
  letI := h.monoidalStruct
  exact {
    μIso := fun _ _ => Iso.refl _
    εIso := Iso.refl _
    whiskerLeft_eq := by intros; simp; erw [Category.id_comp]; rfl
    whiskerRight_eq := by intros; simp; erw [Category.id_comp]; rfl
    tensorHom_eq := by intros; simp; erw [Category.id_comp]; rfl
    associator_eq := by intros; simp; erw [Category.id_comp, id_whiskerRight, Category.id_comp]; rfl
    leftUnitor_eq := by intros; simp; erw [Category.id_comp, id_whiskerRight, Category.id_comp]; rfl
    rightUnitor_eq := by intros; simp; erw [Category.id_comp, whiskerLeft_id, Category.id_comp]; rfl }

/-- The original coherence identities descend by faithfulness. -/
@[instance_reducible] def monoidal : MonoidalCategory (Framed K C) :=
  letI := h.monoidalStruct
  Monoidal.induced _ h.inducingData

/-- The comparison back to the ambient category is strong monoidal. -/
@[instance_reducible] def forgetMonoidal : letI := h.monoidal
    (Framed.forget K C).Monoidal :=
  letI := h.monoidalStruct
  Monoidal.fromInducedMonoidal _ h.inducingData

theorem monoidalPreadditive : letI := h.monoidal
    MonoidalPreadditive (Framed K C) := by
  let := h.monoidal
  exact {
    whiskerLeft_zero := fun {X Y Z} => Subtype.ext
      (show X.obj ◁ (0 : Y.obj ⟶ Z.obj) = 0 from whiskerLeft_zero)
    zero_whiskerRight := fun {X Y Z} => Subtype.ext
      (show (0 : Y.obj ⟶ Z.obj) ▷ X.obj = 0 from zero_whiskerRight)
    whiskerLeft_add := fun {X _ _} f g => Subtype.ext
      (show X.obj ◁ (f.val + g.val) = _ from whiskerLeft_add _ _)
    add_whiskerRight := fun {X _ _} f g => Subtype.ext
      (show (f.val + g.val) ▷ X.obj = _ from add_whiskerRight _ _) }

theorem monoidalLinear : letI := h.monoidal
    letI := h.monoidalPreadditive
    MonoidalLinear K (Framed K C) := by
  let := h.monoidal
  let := h.monoidalPreadditive
  exact {
    whiskerLeft_smul := fun X {_ _} r f => Subtype.ext (MonoidalLinear.whiskerLeft_smul X.obj (r : k) f.val)
    smul_whiskerRight := fun r {_ _} f X => Subtype.ext (MonoidalLinear.smul_whiskerRight (r : k) f.val X.obj) }

end CatLib.AlgebraicTensorCoordinates.DefinedOver
