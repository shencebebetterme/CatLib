/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:27:53 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Induction
public import CatLib.FusionCategory.MugerLattice

/-! # The centralizer of the canonical representation subcategory

Write `E` for the equivariant objects whose carriers are sums of tensor
units. Its Müger centralizer is `(C₁)ᴳ`. In particular `E` has dimension
`|G|` and its centralizer has dimension `|G| * FPdim(C₁)`.

See Drinfeld, Gelaki, Nikshych and Ostrik, *On braided fusion categories*,
§4, on the relation between crossed braidings and equivariantization.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.Monoidal
open scoped Classical
namespace CatLib
open CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]

namespace CrossedBraiding
variable {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- The neutral component with the restricted braiding and inherited fusion structure. -/
@[instance_reducible] def neutralBraidedFusion : BraidedFusionCategory k (γ.Component 1) :=
  letI := γ.neutralFusionCategory
  letI := B.neutralBraided
  BraidedFusionCategory.ofExisting k _

end CrossedBraiding

variable [Fintype G] [NeZero (Fintype.card G : k)]

namespace EquivariantObject

/-- The canonical representation subcategory `E ⊆ Cᴳ`, defined by the condition
`U(X) ≅ 𝟙 ⊞ ⋯ ⊞ 𝟙`. The equivariance need not be trivial. -/
def unitClasses (k G C : Type*) [Field k] [IsAlgClosed k] [Group G] [Fintype G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] [NeZero (Fintype.card G : k)] :
    ClosedSimpleClasses k (EquivariantObject G C) :=
  (ClosedSimpleClasses.trivial k).comapTensor (forget G C)

theorem unitClasses_property (X : EquivariantObject G C) :
    (unitClasses k G C).property X ↔ IsSumOfTensorUnits X.obj :=
  ((ClosedSimpleClasses.trivial k).comapTensor_property (forget G C) X).trans
    (ClosedSimpleClasses.trivial_property X.obj)

/-- The dimension of the canonical representation subcategory is `|G|`. -/
theorem fpDim_unitClasses [Fintype (SimpleClass (EquivariantObject G C))] :
    (unitClasses k G C).fpDim = Fintype.card G := by
  let S := ClosedSimpleClasses.trivial (C := C) k
  have h : ∀ i, S.mem i → ∀ g : G, S.property ((act C g).obj i.rep) := by
    rintro i (hi : i = fusionUnitClass k) g
    subst i
    exact S.property.prop_of_iso (εIso (act C g) ≪≫
      ((act C g).mapIso (fusionUnitClassRepIso k)).symm) S.property.prop_unit
  rw [unitClasses, S.fpDim_equivariant h, ClosedSimpleClasses.fpDim_trivial, mul_one]

end EquivariantObject

open EquivariantObject

namespace FusionGrading

variable (γ : FusionGrading k C G)

/-- The fusion subcategory `(C₁)ᴳ` of neutral equivariant objects. -/
def neutralEquivariants : ClosedSimpleClasses k (EquivariantObject G C) :=
  γ.neutralClasses.comapTensor (forget G C)

theorem neutralEquivariants_property (X : EquivariantObject G C) :
    γ.neutralEquivariants.property X ↔ γ.component k C 1 X.obj :=
  γ.neutralClasses.comapTensor_property (forget G C) X

end FusionGrading

namespace CrossedBraiding

variable {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- Gauging a `G`-crossed fusion category produces a braided fusion category
when `|G|` is invertible in `k`. Its underlying category is `Cᴳ`. -/
@[instance_reducible] def gaugedFusion : BraidedFusionCategory k (EquivariantObject G C) :=
  letI := B.gauging
  BraidedFusionCategory.ofExisting k _

include B in
/-- The dimension of the neutral equivariant objects is `|G| * FPdim(C₁)`. -/
theorem fpDim_neutralEquivariants [Fintype (SimpleClass (EquivariantObject G C))] :
    γ.neutralEquivariants.fpDim = Fintype.card G * γ.neutralClasses.fpDim :=
  γ.neutralClasses.fpDim_equivariant fun i hi g =>
    B.translate_neutral g ((γ.component_simple_rep 1 i).mpr hi)

/-- The canonical representation subcategory has centralizer `E' = (C₁)ᴳ`.
One implication only needs the regular object `Ind 𝟙` as a test. -/
theorem centralizer_unitClasses :
    letI := B.gaugedFusion
    (unitClasses k G C).centralizer = γ.neutralEquivariants := by
  let := B.gaugedFusion
  apply le_antisymm
  · rw [← ClosedSimpleClasses.property_le_iff, centralizerClasses_property]
    intro X h
    apply (γ.neutralEquivariants_property X).mpr
    exact B.neutral_of_centralizes_regular X
      (h _ ((unitClasses_property _).mpr regular_units))
  · rw [← ClosedSimpleClasses.property_le_iff, centralizerClasses_property]
    intro X hx Y hy
    exact B.centralizes_of_neutral_of_units X Y ((γ.neutralEquivariants_property X).mp hx)
      ((unitClasses_property Y).mp hy)

end CrossedBraiding
end CatLib
