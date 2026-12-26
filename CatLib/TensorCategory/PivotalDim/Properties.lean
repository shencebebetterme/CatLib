/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.PivotalDim.
-/
module
/-
Scalar dimensions in a pivotal category whose unit object has scalar endomorphisms.
-/
public import CatLib.TensorCategory.Center.Averaging.Mate.Properties
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.PivotalDim
public import CatLib.TensorCategory.PivotalTrace.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Scalar dimensions in a pivotal category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

section Compat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalStructure C]

omit [RightRigidCategory C] [PivotalStructure C] in
/-- An endomorphism of the unit object slides through a morphism `Z ⊗ 𝟙 ⟶ 𝟙`. -/
theorem whiskerLeft_comp_eq_comp_unit {Z : C} (e : Z ⊗ 𝟙_ C ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ 𝟙_ C) :
    Z ◁ w ≫ e = e ≫ w := by
  calc
    _ = 𝟙 _ ⊗≫ ((Z ⊗ 𝟙_ C) ◁ w ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (e ▷ 𝟙_ C ≫ 𝟙_ C ◁ w) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The right trace of an endomorphism of the unit object is that endomorphism times the
dimension of the unit object. -/
theorem rightTrace_unit (w : 𝟙_ C ⟶ 𝟙_ C) : rightTrace w = rightDim (𝟙_ C) ≫ w := by
  simp only [rightDim, rightTrace_formula, inverseQuantumTrace]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_comp_eq_comp_unit]
  simp

/-- The dimension of a tensor product is the left trace of the dimension of the first factor
acting on the second. -/
theorem rightDim_tensor (X Y : C) :
    rightDim (X ⊗ Y) = rightTrace ((λ_ Y).inv ≫ rightDim X ▷ Y ≫ (λ_ Y).hom) := by
  rw [rightDim, rightTrace_tensor, @Pivotal.leftPartialTrace_id C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y,
    ← rightTrace_eq]

/-- The dimension of the unit object of a pivotal category is the identity. -/
theorem rightDim_unit : rightDim (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have h1 : rightDim (𝟙_ C ⊗ 𝟙_ C) = rightDim (𝟙_ C) ≫ rightDim (𝟙_ C) := by
    rw [rightDim_tensor, rightTrace_unit]
    congr 1
    simp [unitors_equal, unitors_inv_equal]
  have h2 : rightDim (𝟙_ C ⊗ 𝟙_ C) = rightDim (𝟙_ C) := by
    dsimp only [rightDim]
    rw [← (λ_ (𝟙_ C)).hom_inv_id, rightTrace_comp_comm, Iso.inv_hom_id]
  have := isIso_rightDim_unit (C := C)
  exact (cancel_epi (rightDim (𝟙_ C))).1 (by rw [← h1, h2, Category.comp_id])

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
  have hd := rightDim_unit (C := C)
  rw [rightDim_eq] at hd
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

end Compat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C]

variable [MonoidalPreadditive C]

variable [MonoidalLinear k C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- The scalar trace is linear. -/
theorem scalarRightTrace_smul {X : C} (a : k) (f : X ⟶ X) :
    scalarRightTrace k (a • f) = a * scalarRightTrace k f := by
  rw [scalarRightTrace, scalarRightTrace, rightTrace_smul, CatLib.endScalar_smul]

attribute [local instance] leftDualPairing

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The right trace of the identity of `X`, for the two-sided dual `Xᘁ` of a pivotal category,
is the scalar dimension of `X`. -/
theorem rightTrace_leftDualPairing_id (X : C) :
    Pivotal.leftTrace X (Xᘁ : C) (𝟙 X) = scalarRightDim k X • 𝟙 (𝟙_ C) := by
  rw [← rightTrace_eq]
  exact (CatLib.endScalar_smul_id_eq hunit (rightDim X)).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The left trace of the identity of `X`, for the two-sided dual `Xᘁ` of a pivotal category,
is the scalar of the right trace of the pivotal category. -/
theorem leftTrace_leftDualPairing_id (X : C) :
    Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) =
      CatLib.endScalar k (leftTrace (𝟙 X)) • 𝟙 (𝟙_ C) := by
  rw [← leftTrace_eq]
  exact (CatLib.endScalar_smul_id_eq hunit (leftTrace (𝟙 X))).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a spherical category the right trace of the identity of `X`, for the two-sided dual
`Xᘁ`, is the scalar dimension of `X`. -/
theorem leftTrace_leftDualPairing_id_of_isSpherical [TraceSpherical C] (X : C) :
    Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) = scalarRightDim k X • 𝟙 (𝟙_ C) := by
  rw [leftTrace_leftDualPairing_id k hunit, ChosenPivotal.trace_eq]
  rfl

end CatLib.ChosenPivotal
