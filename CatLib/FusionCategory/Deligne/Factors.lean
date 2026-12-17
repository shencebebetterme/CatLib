/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:40:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BraidedTensorProduct
public import CatLib.CategoryTheory.Linear.MatrixBraiding
public import CatLib.CategoryTheory.Monoidal.UnitSections
public import CatLib.FusionCategory.DeligneProduct
public import CatLib.FusionCategory.Dimension.Dominant

/-! # Tensor factors in the fusion Deligne product

We use the matrix model. The embeddings `X ↦ X ⊠ 𝟙` and `Y ↦ 𝟙 ⊠ Y`
are fully faithful since the other tensor unit has scalar endomorphisms.
They preserve the componentwise braiding whenever both factors are braided.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct
namespace CatLib.DeligneTensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
  [FusionCategory k C] [FusionCategory k D]

local notation "L" => LinearTensorProduct k C D
local notation "Q" => FusionProduct k C D

/-- The singleton-family exterior product `C × D ⥤ C ⊠ D`. -/
abbrev purePairs := LinearTensorProduct.exterior k C D ⋙ Mat_.embedding L

/-- Tensor with the unit of `D`. -/
abbrev leftFactor : C ⥤ Q :=
  (Prod.sectL C (𝟙_ D) ⋙ LinearTensorProduct.exterior k C D) ⋙ Mat_.embedding L

/-- Tensor with the unit of `C`. -/
abbrev rightFactor : D ⥤ Q :=
  (Prod.sectR (𝟙_ C) D ⋙ LinearTensorProduct.exterior k C D) ⋙ Mat_.embedding L

private theorem scalarEnd {X : C} [Simple X] (f : X ⟶ X) : ∃ a : k, f = a • 𝟙 X := by
  obtain ⟨a,h⟩ := (split_of_isAlgClosed C k X).2 (End.of f)
  exact ⟨a, by simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm⟩

/-- The left inclusion is full even before taking the additive envelope. -/
instance leftPureFull : (Prod.sectL C (𝟙_ D) ⋙ LinearTensorProduct.exterior k C D).Full where
  map_surjective {X Y} f := by
    let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
    change ∃ g : X ⟶ Y, g ⊗ₜ[k] 𝟙 (𝟙_ D) = f
    change (X ⟶ Y) ⊗[k] (𝟙_ D ⟶ 𝟙_ D) at f
    induction f using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨r,rfl⟩ := scalarEnd k D b
      exact ⟨r • a, by rw [TensorProduct.smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b, TensorProduct.add_tmul _ _ _⟩

/-- The right inclusion is full even before taking the additive envelope. -/
instance rightPureFull : (Prod.sectR (𝟙_ C) D ⋙ LinearTensorProduct.exterior k C D).Full where
  map_surjective {X Y} f := by
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    change ∃ g : X ⟶ Y, 𝟙 (𝟙_ C) ⊗ₜ[k] g = f
    change (𝟙_ C ⟶ 𝟙_ C) ⊗[k] (X ⟶ Y) at f
    induction f using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨r,rfl⟩ := scalarEnd k C a
      exact ⟨r • b, by rw [TensorProduct.smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b, TensorProduct.tmul_add _ _ _⟩

/-- Full faithfulness of `X ↦ X ⊠ 𝟙`. -/
def leftFullyFaithful : (leftFactor k C D).FullyFaithful := by
  letI := faithful_of_fusionTensorFunctor k (leftFactor k C D)
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- Full faithfulness of `Y ↦ 𝟙 ⊠ Y`. -/
def rightFullyFaithful : (rightFactor k C D).FullyFaithful := by
  letI := faithful_of_fusionTensorFunctor k (rightFactor k C D)
  exact Functor.FullyFaithful.ofFullyFaithful _

variable [BraidedCategory C] [BraidedCategory D]

/-- The matrix braiding extends to the abelian universal bifunctor by its comparison
with the singletons. -/
instance : (ofFusion k C D).tensor.obj.Braided := by
  letI : (ofFusionExteriorIso k C D).symm.hom.IsMonoidal :=
    Functor.Monoidal.natTransIsMonoidal_of_transport (ofFusionExteriorIso k C D).symm
  exact { (inferInstance : (ofFusion k C D).tensor.obj.Monoidal) with
    braided := (Functor.LaxBraided.ofNatIso (ofFusionExteriorIso k C D).symm).braided }

end CatLib.DeligneTensorProduct
