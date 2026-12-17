/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:25:28 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.StandardDuality
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # Unitary ribbon and modular tensor categories

For a unitary braiding the canonical ribbon structure is characterized by
positive dimensions of simple objects. The unitary ribbon condition records
this normalization, unitarity of the braiding and twist, and agreement of
its trace with the standard dagger solutions on simple representatives. The
modularity test uses the categorical, unnormalized S-matrix.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory

namespace CatLib

universe v u

/-- Each simple isomorphism class has a representative admitting a standard dagger
solution whose two closures compute the chosen ribbon trace on every endomorphism.
A representative may use any isomorphic model of the simple and any choice of dual. -/
def RibbonStructure.HasStandardSolutions {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
    [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [DaggerCategory C]
    (r : RibbonStructure C) : Prop :=
  ∀ i : SimpleClass C, ∃ X Y : C, Nonempty (X ≅ i.rep) ∧
    ∃ p : ExactPairing X Y, DualitySolution.IsStandard p ∧ ∀ f : X ⟶ X,
      DualitySolution.cupClosure p f = (r.trace f).asHom ∧
      DualitySolution.capClosure p f = (r.trace f).asHom

/-- A positive unitary ribbon structure on the specified complex fusion category.
The restriction to simple objects avoids imposing positivity on the zero object. -/
structure IsUnitaryRibbon {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [BraidedCategory C] [DaggerCategory C] (r : RibbonStructure C) : Prop where
  braiding_unitary (X Y : C) : IsUnitaryIso (β_ X Y)
  twist_unitary (X : C) : IsUnitaryIso (r.θ.app X)
  dimension_positive (X : C) [Simple X] : ∃ d : ℝ, 0 < d ∧
    (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (r.trace (𝟙 X)) = (d : ℂ)

  /-- The spherical ribbon trace is the trace of standard dagger solutions on simples. -/
  standard_solutions : r.HasStandardSolutions

/-- A braided unitary fusion category has unitary crossings. -/
class UnitaryBraidedFusionCategory (C : Type u) [Category.{v} C]
    extends BraidedFusionCategory ℂ C, UnitaryFusionCategory C where
  braiding_unitary (X Y : C) : IsUnitaryIso (β_ X Y)

/-- A unitary ribbon fusion category has a positive unitary ribbon structure
on its given C*-tensor category. -/
class UnitaryRibbonFusionCategory (C : Type u) [Category.{v} C]
    extends PremodularCategory ℂ C, UnitaryFusionCategory C where
  unitaryRibbon : IsUnitaryRibbon ribbon

/-- Forget the twist while retaining the same dagger and braiding. -/
@[instance_reducible, instance 100] def UnitaryRibbonFusionCategory.toUnitaryBraidedFusionCategory
    (C : Type u) [Category.{v} C] [h : UnitaryRibbonFusionCategory C] :
    UnitaryBraidedFusionCategory C where
  toBraidedFusionCategory := h.toPremodularCategory.toBraidedFusionCategory
  cstar := h.cstar
  unitaryMonoidal := h.unitaryMonoidal
  braiding_unitary := by
    let := h.monoidalPreadditive
    let : FusionCategory ℂ C := h.toFusionCategory
    exact h.unitaryRibbon.braiding_unitary

/-- Every simple object has a positive real ribbon dimension. -/
theorem UnitaryRibbonFusionCategory.dimension_positive {C : Type u} [Category.{v} C]
    [M : UnitaryRibbonFusionCategory C] (X : C) [Simple X] :
    ∃ d : ℝ, 0 < d ∧ (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (M.ribbon.trace (𝟙 X)) = (d : ℂ) := by
  let := M.monoidalPreadditive
  let : FusionCategory ℂ C := M.toFusionCategory
  exact M.unitaryRibbon.dimension_positive X

/-- Extract standard dagger pairings realizing the chosen ribbon trace on simples. -/
theorem UnitaryRibbonFusionCategory.standardSolutions {C : Type u} [Category.{v} C]
    [M : UnitaryRibbonFusionCategory C] : M.ribbon.HasStandardSolutions := by
  let := M.monoidalPreadditive
  let : FusionCategory ℂ C := M.toFusionCategory
  exact M.unitaryRibbon.standard_solutions

/-- A unitary modular tensor category has one complex fusion structure, a
C*-dagger with unitary tensor constraints, and its positive unitary ribbon
structure with nonsingular categorical S-matrix. -/
class UnitaryModularTensorCategory (C : Type u) [Category.{v} C]
    extends ModularFusionCategory ℂ C, UnitaryRibbonFusionCategory C

/-- Combine the existing modular structure and compatible C*-tensor structure.
All hypotheses refer to the specific braiding, twist and duals on the given category. -/
abbrev UnitaryModularTensorCategory.ofExisting (C : Type u) [Category.{v} C]
    [M : ModularFusionCategory ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
    (hr : IsUnitaryRibbon M.ribbon) :
    UnitaryModularTensorCategory C where
  toModularFusionCategory := inferInstance
  cstar := inferInstance
  unitaryMonoidal := inferInstance
  unitaryRibbon := hr

/-- A complex unitary modular tensor category. -/
abbrev UMTC (C : Type u) [Category.{v} C] := UnitaryModularTensorCategory C

end CatLib
