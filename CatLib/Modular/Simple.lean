/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.GrothendieckRing
public import CatLib.Modular.SMatrix
public import CatLib.TensorCategory.SquaredNorm

@[expose] public section
open CatLib.TensorCategory (globalDim)
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# Dimensions and Hopf link scalars of simple objects

In a semisimple pivotal category with simple unit an object with scalar endomorphisms has nonzero
dimension. In a braided fusion category the Hopf link scalar is determined by the multiplicities of
the simple classes, whence the fusion rule for the rows of the S-matrix. In a spherical fusion
category the global dimension is the sum of the squared dimensions.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace CatLib.FusionCategory

universe w v u

section Nonzero

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasSchurDecomposition C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalStructure C] [HasScalarEnd k (𝟙_ C)]

omit [Abelian C] [HasSchurDecomposition C] [MonoidalPreadditive C] in
/-- Every morphism `X ⊗ Xᘁ ⟶ 𝟙_ C` is an endomorphism of `X` followed by the pivotal evaluation. -/
lemma exists_comp_pivotalIso_eq {X : C} (r : X ⊗ Xᘁ ⟶ 𝟙_ C) :
    ∃ g : X ⟶ X, ((g ≫ (ChosenPivotal.pivotalIso X).hom) ▷ Xᘁ) ≫ ε_ Xᘁ (Xᘁ)ᘁ = r := by
  let e := tensorRightHomEquiv X Xᘁ (Xᘁ)ᘁ (𝟙_ C)
  refine ⟨e r ≫ (λ_ (Xᘁ)ᘁ).hom ≫ (ChosenPivotal.pivotalIso X).inv, ?_⟩
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  conv_rhs => rw [← e.symm_apply_apply r]
  change _ = (e r) ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ Xᘁ (Xᘁ)ᘁ ≫ (ρ_ _).hom
  generalize e r = f
  monoidal

/-- An object with scalar endomorphisms has nonzero dimension. -/
theorem qdim_ne_zero (X : C) [Simple (𝟙_ C)] [HasScalarEnd k X] (hX : 𝟙 X ≠ 0) :
    qdim k X ≠ 0 := by
  have hη : η_ X Xᘁ ≠ 0 := fun h => hX <| by
    have h2 : 𝟙 X = (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by
      rw [evaluation_coevaluation_assoc]; simp
    rw [h2, h]
    simp
  have := mono_of_nonzero_from_simple hη
  obtain ⟨r, hr⟩ := HasSimpleBiproducts.exists_retraction_of_simple (η_ X Xᘁ)
  obtain ⟨g, hg⟩ := exists_comp_pivotalIso_eq r
  intro hd
  refine one_ne_zero (α := k) ?_
  calc (1 : k) = endScalar k (𝟙 (𝟙_ C)) := HasScalarEnd.map_id.symm
    _ = endScalar k g * qdim k X := by
      rw [← catTrace_eq_smul_qdim, HasScalarEnd.smul_id, ← hr, ← hg]
      rfl
    _ = 0 := by rw [hd, mul_zero]

end Nonzero

section Decomposition

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [HasSchurDecomposition C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalStructure C] [BraidedCategory C] [HasScalarEnd k (𝟙_ C)] [Finite (SimpleClass C)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

omit [IsAlgClosed k] [∀ (X Y : C), Module.Finite k (X ⟶ Y)] [MonoidalLinear k C] in
/-- The Hopf link scalar in terms of the multiplicities of the simple classes. -/
theorem hopfLinkScalar_eq_sum_multiplicity (X Y : C) :
    hopfLinkScalar k X Y =
      ∑ s : SimpleClass C, (compositionMultiplicity Y s : k) * hopfLinkScalar k X s.rep := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ :=
    (hasSimpleBiproduct_iff Y).mp (HasSimpleBiproducts.decompose Y)
  calc hopfLinkScalar k X Y = ∑ i, hopfLinkScalar k X (f i) :=
        hopfLinkScalar_eq_sum f (fun i => e.hom ≫ biproduct.π f i)
          (fun i => biproduct.ι f i ≫ e.inv) (fun i => by simp)
          (by
            calc ∑ i, (e.hom ≫ biproduct.π f i) ≫ biproduct.ι f i ≫ e.inv
                = e.hom ≫ (∑ i, biproduct.π f i ≫ biproduct.ι f i) ≫ e.inv := by
                  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
              _ = 𝟙 Y := by rw [biproduct.total, Category.id_comp, e.hom_inv_id])
    _ = ∑ i, hopfLinkScalar k X (SimpleClass.of (f i)).rep :=
        Finset.sum_congr rfl fun i _ =>
          hopfLinkScalar_congr (Iso.refl X) (SimpleClass.rep_iso (f i)).some.symm
    _ = _ := by
      rw [← Finset.sum_fiberwise Finset.univ (fun i => SimpleClass.of (f i))]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [compositionMultiplicity_eq_card e, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

omit [IsAlgClosed k] [∀ (X Y : C), Module.Finite k (X ⟶ Y)] [MonoidalLinear k C] in
/-- The dimension in terms of the multiplicities of the simple classes. -/
theorem qdim_eq_sum_multiplicity (Y : C) :
    qdim k Y = ∑ s : SimpleClass C, (compositionMultiplicity Y s : k) * qdim k s.rep := by
  simpa using hopfLinkScalar_eq_sum_multiplicity (k := k) (𝟙_ C) Y

omit [IsAlgClosed k] [HasSchurDecomposition C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  [Finite (SimpleClass C)] in
/-- The dimension is multiplicative. -/
theorem qdim_tensor (X Y : C) : qdim k (X ⊗ Y) = qdim k X * qdim k Y := by
  simpa using (hopfLinkScalar_mul (k := k) (𝟙_ C) X Y).symm

omit [IsAlgClosed k] [∀ (X Y : C), Module.Finite k (X ⟶ Y)] in
/-- The fusion rule for a row of the S-matrix at an object with scalar endomorphisms. -/
theorem hopfLinkScalar_mul_eq_sum (X Y Z : C) [HasScalarEnd k X] :
    hopfLinkScalar k X Y * hopfLinkScalar k X Z =
      qdim k X *
        ∑ W : SimpleClass C, (compositionMultiplicity (Y ⊗ Z) W : k) * hopfLinkScalar k X W.rep := by
  rw [hopfLinkScalar_mul, hopfLinkScalar_eq_sum_multiplicity X (Y ⊗ Z)]

end Decomposition

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalStructure C] [IsFusionCategory k C]

/-- In a pivotal fusion category simple objects have nonzero dimension. -/
theorem qdim_simple_ne_zero (X : C) [Simple X] : qdim k X ≠ 0 :=
  have := IsMultifusionCategory.schur k (C := C)
  have := RingCategory.simpleUnit k (C := C)
  qdim_ne_zero X (id_nonzero X)

variable [TraceSpherical C]

/-- In a spherical fusion category the squared norm is the square of the dimension. -/
theorem squaredNorm_eq_qdim_sq (X : C) [Simple X] : squaredNorm k X = qdim k X ^ 2 := by
  rw [squaredNorm_eq k X (ChosenPivotal.pivotalIso X), sq]
  refine congrArg₂ (· * ·) rfl ?_
  rw [qdim, ← catTrace_id, ChosenPivotal.trace_eq, ChosenPivotal.rightTrace_formula, Category.comp_id]

variable [Finite (SimpleClass C)]

/-- In a spherical fusion category the global dimension is the sum of the squared dimensions. -/
theorem globalDim_eq_sum_qdim_sq : globalDim k C = ∑ s : SimpleClass C, qdim k s.rep ^ 2 := by
  rw [globalDim_eq_sum_squaredNorm]
  simp only [squaredNorm_eq_qdim_sq]

/-- In a spherical fusion category the spherical dimension is the global dimension. -/
theorem sphericalDim_eq_globalDim : sphericalDim k C = globalDim k C := by
  rw [globalDim_eq_sum_qdim_sq]
  rfl

end Fusion

end CatLib.FusionCategory
