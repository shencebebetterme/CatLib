/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.BraidedMate
public import CatLib.TensorCategory.PivotalOfDuals
public import CatLib.TensorCategory.Center.Fusion.Rigid

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-! # The pivotal isomorphism and the half-braidings of the Drinfeld centre -/

open CatLib
open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

open ExactPairing Pivotal

/-- The mate of a morphism `X ⊗ U ⟶ U ⊗ X` for the tensor product pairings is obtained by
bending it first along the pairing of `U` and then along the pairing of `X`. -/
theorem rightMate_tensor_eq_rotate_rotate (X X' U U' : C) [ExactPairing X X'] [ExactPairing U U']
    (m : X ⊗ U ⟶ U ⊗ X) :
    rightMate (X ⊗ U) (U' ⊗ X') (U ⊗ X) (X' ⊗ U') m = rotate X X' (rotate U U' m) := by
  dsimp only [rightMate, rotate]
  rw [tensor_coevaluation, tensor_evaluation]
  monoidal

/-- The inverse of a half-braiding at the dual `U'` of `U` is the half-braiding at `U` bent
along the pairing of `U` with `U'`. -/
theorem HalfBraiding.inv_eq_rotate {X : C} (b : HalfBraiding X) (U U' : C) [ExactPairing U U'] :
    (b.β U').inv = rotate U U' (b.β U).hom := by
  apply Iso.inv_ext
  exact lax_hom_inv_id (fun U => (b.β U).hom) (fun f => b.naturality f) b.monoidal
    b.β_unit_hom U U'

/-- The mate of a half-braiding `X ⊗ U ⟶ U ⊗ X` for the tensor product pairings is the inverse
half-braiding at the dual of `U`, bent along the pairing of `X`. -/
theorem HalfBraiding.rightMate_tensor {X : C} (b : HalfBraiding X) (X' U U' : C)
    [ExactPairing X X'] [ExactPairing U U'] :
    rightMate (X ⊗ U) (U' ⊗ X') (U ⊗ X) (X' ⊗ U') (b.β U).hom = rotate X X' (b.β U').inv := by
  rw [rightMate_tensor_eq_rotate_rotate, b.inv_eq_rotate U U']

/-- If an isomorphism `e : X ≅ Y` intertwines two morphisms `X ⊗ U ⟶ U ⊗ X` and
`Y ⊗ U ⟶ U ⊗ Y`, then so does its inverse. -/
theorem Iso.inv_whiskerRight_comm_of_hom {X Y : C} (e : X ≅ Y) {U : C} {b : X ⊗ U ⟶ U ⊗ X}
    {b' : Y ⊗ U ⟶ U ⊗ Y} (h : e.hom ▷ U ≫ b' = b ≫ U ◁ e.hom) :
    e.inv ▷ U ≫ b = b' ≫ U ◁ e.inv := by
  rw [← cancel_epi (e.hom ▷ U), ← cancel_mono (U ◁ e.hom)]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id, h]

section Chosen

variable [RightRigidCategory C]

/-- The mate of a morphism for the chosen duals, as a mate for explicit pairings. -/
theorem rightAdjointMate_eq_rightMate {X Y : C} (f : X ⟶ Y) :
    rightAdjointMate f = rightMate X (Xᘁ : C) Y (Yᘁ : C) f :=
  rfl

/-- The comparison `(X ⊗ Y)ᘁ ⟶ Yᘁ ⊗ Xᘁ` is the mate of the identity of `X ⊗ Y` between the
chosen pairing and the tensor product pairing. -/
theorem rightDualTensorIso_hom_eq_rightMate (X Y : C) :
    (rightDualTensorIso X Y).hom =
      rightMate (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (𝟙 (X ⊗ Y)) :=
  rfl

/-- The comparison `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` is the mate of the identity of `X ⊗ Y` between the
tensor product pairing and the chosen pairing. -/
theorem rightDualTensorIso_inv_eq_rightMate (X Y : C) :
    (rightDualTensorIso X Y).inv =
      rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (𝟙 (X ⊗ Y)) :=
  rfl

/-- The mate of a morphism between tensor products for the chosen duals corresponds, under
the comparisons `Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ`, to its mate for the tensor product pairings: version with
the inverse comparisons. -/
theorem rightDualTensorIso_inv_comp_rightAdjointMate {A B E F : C} (f : A ⊗ B ⟶ E ⊗ F) :
    (rightDualTensorIso E F).inv ≫ rightAdjointMate f =
      rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f ≫
        (rightDualTensorIso A B).inv := by
  rw [rightDualTensorIso_inv_eq_rightMate, rightDualTensorIso_inv_eq_rightMate,
    rightAdjointMate_eq_rightMate, ← CenterInduction.rightMate_comp,
    ← CenterInduction.rightMate_comp, Category.comp_id, Category.id_comp]

/-- The mate of a morphism between tensor products for the chosen duals corresponds, under
the comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, to its mate for the tensor product pairings. -/
theorem rightAdjointMate_comp_rightDualTensorIso_hom {A B E F : C} (f : A ⊗ B ⟶ E ⊗ F) :
    rightAdjointMate f ≫ (rightDualTensorIso A B).hom =
      (rightDualTensorIso E F).hom ≫
        rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f := by
  rw [rightDualTensorIso_hom_eq_rightMate, rightDualTensorIso_hom_eq_rightMate,
    rightAdjointMate_eq_rightMate, ← CenterInduction.rightMate_comp,
    ← CenterInduction.rightMate_comp, Category.comp_id, Category.id_comp]

/-- The double mate of a morphism between tensor products for the chosen duals corresponds,
under the comparisons of double duals, to its double mate for the tensor product pairings. -/
theorem rightAdjointMate_rightAdjointMate_comp_doubleDualTensorHom {A B E F : C}
    (f : A ⊗ B ⟶ E ⊗ F) :
    rightAdjointMate (rightAdjointMate f) ≫ (doubleDualTensor E F).inv =
      (doubleDualTensor A B).inv ≫
        rightMate ((Fᘁ : C) ⊗ (Eᘁ : C)) (((Eᘁ : C)ᘁ : C) ⊗ ((Fᘁ : C)ᘁ : C))
          ((Bᘁ : C) ⊗ (Aᘁ : C)) (((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C))
          (rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f) := by
  dsimp only [doubleDual, doubleDualTensor, dualIso, Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, ← comp_rightAdjointMate, rightDualTensorIso_inv_comp_rightAdjointMate,
    comp_rightAdjointMate, Category.assoc, Category.assoc,
    rightAdjointMate_comp_rightDualTensorIso_hom]

variable [PivotalStructure C]
open ChosenPivotal (pivotalIso pivotalIso_naturality pivotalIso_tensor)

/-- In a pivotal category, a morphism between tensor products followed by the tensor product
of two pivotal isomorphisms is the tensor product of two pivotal isomorphisms followed by its
double mate for the tensor product pairings. -/
theorem _root_.CatLib.ChosenPivotal.comp_tensorHom_pivotalIso {A B E F : C} (f : A ⊗ B ⟶ E ⊗ F) :
    f ≫ ((pivotalIso E).hom ⊗ₘ (pivotalIso F).hom) =
      ((pivotalIso A).hom ⊗ₘ (pivotalIso B).hom) ≫
        rightMate ((Fᘁ : C) ⊗ (Eᘁ : C)) (((Eᘁ : C)ᘁ : C) ⊗ ((Fᘁ : C)ᘁ : C))
          ((Bᘁ : C) ⊗ (Aᘁ : C)) (((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C))
          (rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f) := by
  rw [← pivotalIso_tensor, ← pivotalIso_tensor, ← Category.assoc, pivotalIso_naturality,
    Category.assoc, Category.assoc, rightAdjointMate_rightAdjointMate_comp_doubleDualTensorHom]

/-- Let `X` carry a half-braiding `b`, its dual a half-braiding `b'` whose components are the
inverse components of `b` bent along the pairing of `X`, and its double dual a half-braiding
`b''` obtained from `b'` in the same way.  Then the pivotal isomorphism `X ≅ Xᘁᘁ` commutes with
`b` and `b''`. -/
theorem HalfBraiding.pivotalIso_hom_comm {X : C} (b : HalfBraiding X)
    (b' : HalfBraiding (Xᘁ : C)) (b'' : HalfBraiding ((Xᘁ : C)ᘁ : C))
    (h' : ∀ U : C, (b'.β U).hom = rotate X (Xᘁ : C) (b.β U).inv)
    (h'' : ∀ U : C, (b''.β U).hom = rotate (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (b'.β U).inv) (U : C) :
    (ChosenPivotal.pivotalIso X).hom ▷ U ≫ (b''.β U).hom =
      (b.β U).hom ≫ U ◁ (ChosenPivotal.pivotalIso X).hom := by
  have h := ChosenPivotal.comp_tensorHom_pivotalIso (b.β U).hom
  rw [b.rightMate_tensor (Xᘁ : C) U (Uᘁ : C), ← h' (Uᘁ : C),
    b'.rightMate_tensor ((Xᘁ : C)ᘁ : C) (Uᘁ : C) ((Uᘁ : C)ᘁ : C), ← h''] at h
  have n := b''.naturality (ChosenPivotal.pivotalIso U).hom
  rw [← cancel_mono ((ChosenPivotal.pivotalIso U).hom ▷ ((Xᘁ : C)ᘁ : C)), Category.assoc, ← n,
    ← Category.assoc, ← tensorHom_def, ← h, tensorHom_def', Category.assoc]

end Chosen

/-- The evaluation of the tensor product of two exact pairings, with every associator and
unitor shown. -/
theorem ExactPairing.tensor_evaluation_eq_comp {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫ Y₂ ◁ ε_ X₁ Y₁ ▷ X₂ ≫
        Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [tensor_evaluation]; monoidal

end CategoryTheory

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

open ExactPairing Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The forgetful functor of the centre sends the mate of a morphism to the mate of the
underlying morphism. -/
theorem forget_map_rightAdjointMate {X Y : Center C} (f : X ⟶ Y) :
    (Center.forget C).map (fᘁ) = ((Center.forget C).map f)ᘁ := by
  simp only [rightAdjointMate, Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_inv, forget_map_rightUnitor_inv, forget_map_leftUnitor_hom]
  rfl

/-- The forgetful functor of the centre sends the evaluation of the tensor product pairing of
two objects of the centre to the evaluation of the tensor product pairing in `C`. -/
theorem forget_map_tensor_evaluation (X Y : Center C) :
    (Center.forget C).map (ε_ (X ⊗ Y) ((Yᘁ : Center C) ⊗ (Xᘁ : Center C))) =
      ε_ ((Center.forget C).obj X ⊗ (Center.forget C).obj Y) (((Center.forget C).obj Y)ᘁ ⊗ ((Center.forget C).obj X)ᘁ) := by
  rw [tensor_evaluation_eq_comp, tensor_evaluation_eq_comp]
  simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_hom, forget_map_associator_inv, forget_map_leftUnitor_hom]
  rfl

/-- The forgetful functor of the centre sends the comparison `(X ⊗ Y)ᘁ ⟶ Yᘁ ⊗ Xᘁ` to that of
`C`. -/
theorem forget_map_rightDualTensorIso_hom (X Y : Center C) :
    (Center.forget C).map (rightDualTensorIso X Y).hom =
      (rightDualTensorIso ((Center.forget C).obj X) ((Center.forget C).obj Y)).hom := by
  apply ChosenPivotal.eq_of_whiskerRight_comp_evaluation_eq
    (B := (Center.forget C).obj X ⊗ (Center.forget C).obj Y)
    (B' := ((Center.forget C).obj Y)ᘁ ⊗ ((Center.forget C).obj X)ᘁ)
  have hZ := congrArg (Center.forget C).map (ChosenPivotal.rightDualIso_hom_whiskerRight_evaluation
    (X := X ⊗ Y) HasRightDual.exact
    (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := (Xᘁ : Center C))
      (Y₂ := (Yᘁ : Center C))))
  have hC := ChosenPivotal.rightDualIso_hom_whiskerRight_evaluation
    (X := (Center.forget C).obj X ⊗ (Center.forget C).obj Y) HasRightDual.exact
    (ExactPairing.tensor (X₁ := (Center.forget C).obj X) (X₂ := (Center.forget C).obj Y)
      (Y₁ := ((Center.forget C).obj X)ᘁ) (Y₂ := ((Center.forget C).obj Y)ᘁ))
  rw [Functor.map_comp, forget_map_whiskerRight] at hZ
  erw [forget_map_tensor_evaluation] at hZ
  exact hZ.trans hC.symm

/-- The forgetful functor of the centre sends the comparison `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` to that of
`C`. -/
theorem forget_map_rightDualTensorIso_inv (X Y : Center C) :
    (Center.forget C).map (rightDualTensorIso X Y).inv =
      (rightDualTensorIso ((Center.forget C).obj X) ((Center.forget C).obj Y)).inv := by
  have h := congrArg (Center.forget C).map (rightDualTensorIso X Y).hom_inv_id
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, forget_map_rightDualTensorIso_hom] at h
  exact Iso.inv_ext' h

/-- The forgetful functor of the centre sends the comparison of double duals
`(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` to that of `C`. -/
theorem forget_map_doubleDualTensorHom (X Y : Center C) :
    (Center.forget C).map ((doubleDualTensor X Y).inv) =
      (doubleDualTensor ((Center.forget C).obj X) ((Center.forget C).obj Y)).inv := by
  dsimp only [doubleDual, doubleDualTensor, dualIso, Iso.trans_inv, Iso.symm_inv]
  rw [Functor.map_comp, forget_map_rightAdjointMate, forget_map_rightDualTensorIso_inv,
    forget_map_rightDualTensorIso_hom]
  rfl

variable [PivotalStructure C]

/-- The pivotal isomorphism of the underlying object commutes with the half-braidings of an
object of the centre and of its double dual. -/
theorem pivotalIso_hom_comm (X : Center C) (U : C) :
    (ChosenPivotal.pivotalIso ((Center.forget C).obj X)).hom ▷ U ≫
        (((Xᘁ : Center C)ᘁ : Center C).2.β U).hom =
      (X.2.β U).hom ≫ U ◁ (ChosenPivotal.pivotalIso ((Center.forget C).obj X)).hom :=
  HalfBraiding.pivotalIso_hom_comm (X := (Center.forget C).obj X) (Sigma.snd X)
    (Sigma.snd (Xᘁ : Center C)) (Sigma.snd ((Xᘁ : Center C)ᘁ : Center C))
    (Center.dual_crossing_eq_rotate X) (Center.dual_crossing_eq_rotate (Xᘁ : Center C)) U

/-- The inverse pivotal isomorphism of the underlying object commutes with the half-braidings
of the double dual of an object of the centre and of the object. -/
theorem pivotalIso_inv_comm (X : Center C) (U : C) :
    (ChosenPivotal.pivotalIso ((Center.forget C).obj X)).inv ▷ U ≫ (X.2.β U).hom =
      (((Xᘁ : Center C)ᘁ : Center C).2.β U).hom ≫
        U ◁ (ChosenPivotal.pivotalIso ((Center.forget C).obj X)).inv :=
  Iso.inv_whiskerRight_comm_of_hom _ (pivotalIso_hom_comm X U)

end Center

end CatLib.TensorCategory
