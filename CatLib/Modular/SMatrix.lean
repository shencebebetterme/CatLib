/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Spherical
public import CatLib.TensorCategory.PartialTrace.Families
public import CatLib.TensorCategory.Pivotal.Spherical.Families

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Elementary properties of the Hopf link scalar -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Monoidal

variable [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding is natural in both objects. -/
lemma monodromy_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (β_ X' Y').hom ≫ (β_ Y' X').hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (f ⊗ₘ g) := by
  simp

/-- The double braiding with the unit is trivial. -/
lemma monodromy_unit_left (X : C) :
    (β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom = 𝟙 _ := by
  simp

/-- The double braiding with a tensor product: braid past the first factor, go around the second,
and braid back. -/
lemma monodromy_tensor_right (X Y Z : C) :
    (α_ X Y Z).hom ≫ ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ≫ (α_ X Y Z).inv =
      (β_ X Y).hom ▷ Z ≫ ((α_ Y X Z).hom ≫ Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫ (α_ Y X Z).inv) ≫
        (β_ Y X).hom ▷ Z := by
  simp [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]

end Monoidal

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]

/-- Tensoring with the unit does not change the dimension. -/
lemma catDim_tensorUnit_tensor (X : C) : ChosenPivotal.dim (𝟙_ C ⊗ X) = ChosenPivotal.dim X :=
  catDim_congr (λ_ X)

variable [Preadditive C] [Linear k C] [HasScalarEnd k (𝟙_ C)]

/-- Isomorphic objects have the same dimension. -/
lemma qdim_congr {X Y : C} (e : X ≅ Y) : qdim k X = qdim k Y := by
  rw [qdim, qdim, catDim_congr e]

/-- The unit has dimension one. -/
@[simp]
lemma qdim_tensorUnit : qdim k (𝟙_ C) = 1 := by
  rw [qdim, catDim_unit, HasScalarEnd.map_id]

/-- The trace of a scalar is that scalar times the dimension. -/
lemma catTrace_eq_smul_qdim [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} (c : k) :
    endScalar k (ChosenPivotal.leftTrace (c • 𝟙 X)) = c * qdim k X := by
  rw [ChosenPivotal.leftTrace_smul, endScalar_smul, catTrace_id, qdim]

/-- An object and its dual have the same dimension. -/
lemma qdim_rightDual [TraceSpherical C] (X : C) : qdim k (Xᘁ) = qdim k X := by
  rw [qdim, qdim, catDim_rightDual_eq]

variable [BraidedCategory C]

/-- The Hopf link depends on its colours only up to isomorphism. -/
lemma hopfLinkScalar_congr {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    hopfLinkScalar k X Y = hopfLinkScalar k X' Y' := by
  have h : (β_ X' Y').hom ≫ (β_ Y' X').hom =
      (e.inv ⊗ₘ e'.inv) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom ≫ (e.hom ⊗ₘ e'.hom)) := by
    rw [← monodromy_naturality, tensorHom_comp_tensorHom_assoc]
    simp
  rw [hopfLinkScalar, hopfLinkScalar]
  conv_rhs => rw [h, ChosenPivotal.leftTrace_comp_comm]
  simp

/-- The Hopf link is symmetric in its colours. -/
lemma hopfLinkScalar_comm (X Y : C) : hopfLinkScalar k X Y = hopfLinkScalar k Y X := by
  rw [hopfLinkScalar, hopfLinkScalar, ChosenPivotal.leftTrace_comp_comm]

/-- The S-matrix is symmetric. -/
lemma sMatrix_comm (X Y : SimpleClass C) : sMatrix k C X Y = sMatrix k C Y X :=
  hopfLinkScalar_comm _ _

/-- The Hopf link with the unit as first colour is the dimension of the second. -/
@[simp]
lemma hopfLinkScalar_unit_left (X : C) : hopfLinkScalar k (𝟙_ C) X = qdim k X := by
  rw [hopfLinkScalar, monodromy_unit_left, catTrace_id, catDim_tensorUnit_tensor, qdim]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The scalar by which closing a loop of `Y` around an object with scalar endomorphisms acts. -/
noncomputable def loopScalar (k : Type w) [Field k] [Linear k C] (X Y : C) [HasScalarEnd k X] : k :=
  endScalar k (rightPartialTrace Y ((β_ X Y).hom ≫ (β_ Y X).hom))

variable (k) in
omit [HasScalarEnd k (𝟙_ C)] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A loop of `Y` round `X` acts by `loopScalar`. -/
lemma rightPartialTrace_monodromy (X Y : C) [HasScalarEnd k X] :
    rightPartialTrace Y ((β_ X Y).hom ≫ (β_ Y X).hom) = loopScalar k X Y • 𝟙 X :=
  (HasScalarEnd.smul_id _).symm

/-- The Hopf link is `loopScalar` times the dimension. -/
lemma hopfLinkScalar_eq_loopScalar_mul (X Y : C) [HasScalarEnd k X] :
    hopfLinkScalar k X Y = loopScalar k X Y * qdim k X := by
  rw [hopfLinkScalar, catTrace_tensor_eq, rightPartialTrace_monodromy k, catTrace_eq_smul_qdim]

omit [HasScalarEnd k (𝟙_ C)] in
/-- A loop of a tensor product acts as the product of the two loops. -/
lemma loopScalar_tensor (X Y Z : C) [HasScalarEnd k X] :
    loopScalar k X (Y ⊗ Z) = loopScalar k X Y * loopScalar k X Z := by
  rw [loopScalar, HasScalarEnd.endScalar_eq_iff, rightPartialTrace_tensor, monodromy_tensor_right,
    rightPartialTrace_naturality, rightPartialTrace_whiskerLeft, rightPartialTrace_monodromy k,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, rightPartialTrace_smul, rightPartialTrace_monodromy k,
    smul_smul, mul_comm]

/-- Multiplication rule for the Hopf link: around an object with scalar endomorphisms two loops
act as their product. -/
lemma hopfLinkScalar_mul (X Y Z : C) [HasScalarEnd k X] :
    hopfLinkScalar k X Y * hopfLinkScalar k X Z = qdim k X * hopfLinkScalar k X (Y ⊗ Z) := by
  simp only [hopfLinkScalar_eq_loopScalar_mul, loopScalar_tensor]
  ring

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C] [HasScalarEnd k (𝟙_ C)]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The scalar of a finite sum is the sum of the scalars. -/
lemma endScalar_sum {W : C} [HasScalarEnd k W] {ι : Type*} (s : Finset ι) (f : ι → (W ⟶ W)) :
    endScalar k (∑ i ∈ s, f i) = ∑ i ∈ s, endScalar k (f i) :=
  map_sum (⟨⟨endScalar k, HasScalarEnd.endScalar_eq_iff.2 (zero_smul k _).symm⟩, HasScalarEnd.map_add⟩ :
    (W ⟶ W) →+ k) _ _

omit [BraidedCategory C] in
/-- The trace of a finite sum is the sum of the traces. -/
lemma catTrace_sum {W : C} {ι : Type*} (s : Finset ι) (f : ι → (W ⟶ W)) :
    ChosenPivotal.leftTrace (∑ i ∈ s, f i) = ∑ i ∈ s, ChosenPivotal.leftTrace (f i) :=
  map_sum (⟨⟨ChosenPivotal.leftTrace, ChosenPivotal.leftTrace_zero W⟩, ChosenPivotal.leftTrace_add⟩ : (W ⟶ W) →+ (𝟙_ C ⟶ 𝟙_ C)) _ _

omit [MonoidalLinear k C] in
/-- Additivity in the second colour along a splitting of the identity. -/
lemma hopfLinkScalar_eq_sum {X Y : C} {ι : Type*} [Fintype ι] (Z : ι → C)
    (p : ∀ i, Y ⟶ Z i) (s : ∀ i, Z i ⟶ Y) (hsp : ∀ i, s i ≫ p i = 𝟙 (Z i))
    (htot : ∑ i, p i ≫ s i = 𝟙 Y) :
    hopfLinkScalar k X Y = ∑ i, hopfLinkScalar k X (Z i) := by
  have key : ∀ i, ChosenPivotal.leftTrace (X ◁ (p i ≫ s i) ≫ (β_ X Y).hom ≫ (β_ Y X).hom) =
      ChosenPivotal.leftTrace ((β_ X (Z i)).hom ≫ (β_ (Z i) X).hom) := fun i => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ChosenPivotal.leftTrace_comp_comm, Category.assoc]
    simp only [Category.assoc, ← id_tensorHom]
    rw [reassoc_of% monodromy_naturality (𝟙 X) (s i), tensorHom_comp_tensorHom, hsp]
    simp
  calc hopfLinkScalar k X Y
      = endScalar k (ChosenPivotal.leftTrace
          (X ◁ (∑ i, p i ≫ s i) ≫ (β_ X Y).hom ≫ (β_ Y X).hom)) := by
        rw [htot, MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl
    _ = ∑ i, hopfLinkScalar k X (Z i) := by
        rw [whiskerLeft_sum, Preadditive.sum_comp, catTrace_sum, endScalar_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [key, hopfLinkScalar]

end CatLib.FusionCategory
