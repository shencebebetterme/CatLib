/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.PivotalDim.
-/
module
/-
Scalar dimensions in a pivotal category whose unit object has scalar endomorphisms.
-/
public import Canon.Lemmas.Center.Mate.Additional
public import Canon.Lemmas.TensorCat.EndScalar.Additional
public import Canon.Lemmas.TensorCat.PivotalDim
public import Canon.Lemmas.TensorCat.PivotalTrace.Additional

@[expose] public section
/-! # Scalar dimensions in a pivotal category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

namespace PivotalCategoryB

section Compat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- An endomorphism of the unit object slides through a morphism `Z ⊗ 𝟙 ⟶ 𝟙`. -/
theorem whiskerLeft_comp_eq_comp_unit {Z : C} (e : Z ⊗ 𝟙_ C ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ 𝟙_ C) :
    Z ◁ w ≫ e = e ≫ w := by
  calc
    _ = 𝟙 _ ⊗≫ ((Z ⊗ 𝟙_ C) ◁ w ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (e ▷ 𝟙_ C ≫ 𝟙_ C ◁ w) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The left trace of an endomorphism of the unit object is that endomorphism times the
dimension of the unit object. -/
theorem leftTrace_unit (w : 𝟙_ C ⟶ 𝟙_ C) : leftTrace w = dim (𝟙_ C) ≫ w := by
  dsimp only [dim, leftTrace]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_comp_eq_comp_unit]
  simp

/-- The dimension of a tensor product is the left trace of the dimension of the first factor
acting on the second. -/
theorem dim_tensor (X Y : C) :
    dim (X ⊗ Y) = leftTrace ((λ_ Y).inv ≫ dim X ▷ Y ≫ (λ_ Y).hom) := by
  rw [dim, leftTrace_tensor, @Pivotal.leftPartialTrace_id C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y,
    ← leftTrace_eq]
  rfl

/-- The dimension of the unit object of a pivotal category is the identity. -/
theorem dim_unit : dim (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have h1 : dim (𝟙_ C ⊗ 𝟙_ C) = dim (𝟙_ C) ≫ dim (𝟙_ C) := by
    rw [dim_tensor, leftTrace_unit]
    congr 1
    simp [unitors_equal, unitors_inv_equal]
  have h2 : dim (𝟙_ C ⊗ 𝟙_ C) = dim (𝟙_ C) := by
    dsimp only [dim]
    rw [← (λ_ (𝟙_ C)).hom_inv_id, leftTrace_comp_comm, Iso.inv_hom_id]
  have := isIso_dim_unit (C := C)
  exact (cancel_epi (dim (𝟙_ C))).1 (by rw [← h1, h2, Category.comp_id])

attribute [local instance] leftDualPairing

/-- The unit object, as its own two-sided dual, is compatible with the pivotal structure: the
two mates of its identity, between the unit pairing and the pivotal pairings, agree. -/
theorem matesAgree_id_unit :
    @Pivotal.MatesAgree C _ _ (𝟙_ C) (𝟙_ C) (𝟙_ C) _ _ _ _ (leftDualPairing (𝟙_ C))
      (𝟙 (𝟙_ C)) := by
  dsimp only [Pivotal.MatesAgree]
  apply CenterInduction.eq_leftMate_of_coevaluation
  have h := @Pivotal.rightMate_evaluation C _ _ (𝟙_ C) (𝟙_ C) (𝟙_ C) _ _
    (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) (𝟙 (𝟙_ C))
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [hε, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  have hd := dim_unit (C := C)
  rw [dim_eq] at hd
  rw [hη, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    ← cancel_mono (ρ_ (𝟙_ C)).hom, Category.assoc, h, hd, Iso.inv_hom_id]

/-- The right dual `Bᘁ ⊗ Aᘁ` of `A ⊗ B`, with the tensor products of the pivotal pairings, is
compatible with the right dual `(A ⊗ B)ᘁ` and its pivotal pairings. -/
theorem matesAgree_id_tensor_rightDual (A B : C) :
    Pivotal.MatesAgree (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (A ⊗ B) ((A ⊗ B)ᘁ : C) (𝟙 (A ⊗ B)) := by
  dsimp only [Pivotal.MatesAgree]
  apply CenterInduction.eq_leftMate_of_evaluation
  have hr : Pivotal.rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (A ⊗ B) ((A ⊗ B)ᘁ : C) (𝟙 (A ⊗ B)) =
      (rightDualTensorIso A B).hom := rfl
  rw [hr, id_whiskerRight, Category.id_comp, ← leftDualPairing_tensor_evaluation A B,
    ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

section

variable {A A' B B' : C} [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B]

/-- If two-sided duals `A'` of `A` and `B'` of `B` are compatible with the pivotal structure,
so is the two-sided dual `B' ⊗ A'` of `A ⊗ B`. -/
theorem matesAgree_id_tensor (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A))
    (hB : Pivotal.MatesAgree B B' B (Bᘁ : C) (𝟙 B)) :
    Pivotal.MatesAgree (A ⊗ B) (B' ⊗ A') (A ⊗ B) ((A ⊗ B)ᘁ : C) (𝟙 (A ⊗ B)) := by
  have h1 := CenterInduction.matesAgree_tensorHom hA hB
  rw [id_tensorHom_id] at h1
  have h2 := CenterInduction.matesAgree_comp h1 (matesAgree_id_tensor_rightDual A B)
  rwa [Category.comp_id] at h2

/-- In a pivotal category the two mates of every morphism agree, for all two-sided duals
that are compatible with the pivotal structure. -/
theorem matesAgree_of_matesAgree_id (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A))
    (hB : Pivotal.MatesAgree B B' B (Bᘁ : C) (𝟙 B)) (f : A ⟶ B) :
    Pivotal.MatesAgree A A' B B' f := by
  have h := CenterInduction.matesAgree_comp (CenterInduction.matesAgree_comp hA (matesAgree f))
    (CenterInduction.matesAgree_id_symm hB)
  rwa [Category.id_comp, Category.comp_id] at h

end

/-- The object `Y`, as a two-sided dual of its right dual `Yᘁ`, is compatible with the pivotal
structure: the pivotal isomorphism of `Yᘁ` is the inverse of the mate of that of `Y`. -/
theorem matesAgree_id_rightDual (Y : C) :
    Pivotal.MatesAgree (Yᘁ : C) Y (Yᘁ : C) ((Yᘁ : C)ᘁ : C) (𝟙 (Yᘁ : C)) := by
  have h1 : Pivotal.MatesAgree ((Yᘁ : C) ⊗ Y) ((Yᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) ((Yᘁ : C) ⊗ Y)
      (((Yᘁ : C) ⊗ Y)ᘁ : C) (𝟙 _) :=
    matesAgree_id_tensor (CenterInduction.matesAgree_id _ _) (CenterInduction.matesAgree_id _ _)
  have h2 : Pivotal.MatesAgree ((Yᘁ : C) ⊗ Y) ((Yᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) (𝟙_ C) (𝟙_ C)
      (ε_ Y (Yᘁ : C)) :=
    matesAgree_of_matesAgree_id h1 matesAgree_id_unit _
  exact CenterInduction.matesAgree_id_symm
    (CenterInduction.matesAgree_id_of_matesAgree_evaluation Y (Yᘁ : C) ((Yᘁ : C)ᘁ : C) h2)

/-- The pivotal isomorphism of a right dual `Yᘁ`, followed by the mate of the pivotal
isomorphism of `Y`, is the identity of `Yᘁ`. -/
theorem pivotalIso_rightDual_hom_comp (Y : C) :
    (pivotalIso (Yᘁ : C)).hom ≫ rightAdjointMate (pivotalIso Y).hom = 𝟙 (Yᘁ : C) := by
  have h := matesAgree_id_rightDual Y
  dsimp only [Pivotal.MatesAgree] at h
  have hr : (pivotalIso Y).inv =
      Pivotal.rightMate (Yᘁ : C) Y (Yᘁ : C) ((Yᘁ : C)ᘁ : C) (𝟙 (Yᘁ : C)) := by
    apply CenterInduction.eq_rightMate_of_coevaluation
    rw [leftDualPairing_coevaluation, id_whiskerRight, Category.comp_id]
  have hl := Pivotal.leftMate_evaluation (Yᘁ : C) Y (Yᘁ : C) ((Yᘁ : C)ᘁ : C) (𝟙 (Yᘁ : C))
  rw [← h, ← hr, id_whiskerRight, Category.id_comp, leftDualPairing_evaluation] at hl
  apply eq_of_whiskerRight_comp_evaluation_eq (B := Y) (B' := (Yᘁ : C))
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation, id_whiskerRight,
    Category.id_comp, ← whisker_exchange_assoc, ← hl, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Compat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

variable [MonoidalPreadditive C]

variable [MonoidalLinear k C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- The scalar trace is linear. -/
theorem scalarTrace_smul {X : C} (a : k) (f : X ⟶ X) :
    scalarTrace k (a • f) = a * scalarTrace k f := by
  rw [scalarTrace, scalarTrace, leftTrace_smul, TensorCat.endScalar_smul hunit]

attribute [local instance] leftDualPairing

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The left trace of the identity of `X`, for the two-sided dual `Xᘁ` of a pivotal category,
is the scalar dimension of `X`. -/
theorem leftTrace_leftDualPairing_id (X : C) :
    Pivotal.leftTrace X (Xᘁ : C) (𝟙 X) = scalarDim k X • 𝟙 (𝟙_ C) := by
  rw [← leftTrace_eq]
  exact (TensorCat.endScalar_smul_id_eq hunit (dim X)).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The right trace of the identity of `X`, for the two-sided dual `Xᘁ` of a pivotal category,
is the scalar of the right trace of the pivotal category. -/
theorem rightTrace_leftDualPairing_id (X : C) :
    Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) =
      TensorCat.endScalar k (rightTrace (𝟙 X)) • 𝟙 (𝟙_ C) := by
  rw [← rightTrace_eq]
  exact (TensorCat.endScalar_smul_id_eq hunit (rightTrace (𝟙 X))).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a spherical category the right trace of the identity of `X`, for the two-sided dual
`Xᘁ`, is the scalar dimension of `X`. -/
theorem rightTrace_leftDualPairing_id_of_isSpherical [IsSpherical C] (X : C) :
    Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) = scalarDim k X • 𝟙 (𝟙_ C) := by
  rw [rightTrace_leftDualPairing_id k hunit, ← IsSpherical.leftTrace_eq_rightTrace]
  rfl

end PivotalCategoryB

end CategoryTheory
