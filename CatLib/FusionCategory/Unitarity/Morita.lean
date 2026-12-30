/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:54:07 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Center
public import CatLib.FusionCategory.Unitarity.CondensationHilbert
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.FusionCategory.Center.Morita
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence

/-! # Morita invariance of unitarizability

Recover the tensor category as the right modules of its canonical
Lagrangian algebra in the Drinfeld center, with the negative convention
for the tensor product. Connected étale condensation therefore descends
unitarizability from the center to its base.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter GradedHilbert TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- A Hilbert model for right modules using the opposite braiding. -/
theorem RightModules.negativeUnitaryModel {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (u : Nonempty (UnitaryModel C)) :
    letI := h.1.1
    letI := negativeMonoidal A
    Nonempty (UnitaryModel (RightModules A)) := by
  let := h.1.1
  let comm := commutative_reverse A
  let := reverseBraiding C
  exact unitaryModel (A := A) ⟨⟨comm, h.1.2⟩, h.2⟩ u

universe v w
variable {C D : Type*} [CategoryTheory.Category.{v} C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

theorem HaveEquivalentCenters.center_unitaryModel_iff (h : HaveEquivalentCenters ℂ C D) :
    Nonempty (UnitaryModel (Center C)) ↔ Nonempty (UnitaryModel (Center D)) := by
  have e : IsBraidedEquivalent ℂ (Center C) (Center D) :=
    (isBraidedEquivalent_iff_nonempty ℂ _ _).mpr h.nonempty_linearBraidedEquivalence
  exact e.isTensorEquivalent.unitaryModel_iff

namespace GradedHilbert.UnitaryModel

/-- Unitarizability ascends to the Drinfeld center. -/
theorem center (u : Nonempty (UnitaryModel C)) :
    Nonempty (UnitaryModel (Center C)) :=
  (HaveEquivalentCenters.ofTensorEquivalence (k := ℂ)
    u.some.tensorEquivalence).center_unitaryModel_iff.mp
      (FusionCenter.unitaryModel_of_unitary u.some.Category)

/-- Unitarizability descends along the canonical Lagrangian algebra. -/
theorem of_center (u : Nonempty (UnitaryModel (Center C))) :
    Nonempty (UnitaryModel C) := by
  let := FusionCategory.center ℂ C
  let A := canonicalAlgebra ℂ C
  let := RightModules.negativeMonoidal A.X
  let m := canonicalAlgebraModulesMonoidal ℂ C
  let F := (canonicalAlgebraModules ℂ C).toFunctor
  let a : F.Additive := Functor.additive_of_preserves_binary_products _
  let l : F.Linear ℂ := inferInstance
  have t : IsTensorEquivalent ℂ C (RightModules A.X) :=
    (isTensorEquivalent_iff ℂ _ _).mpr
      ⟨F.asEquivalence, m, a, l⟩
  exact t.unitaryModel_iff.mpr
    (RightModules.negativeUnitaryModel (canonicalAlgebra_lagrangian ℂ C).1 u)

/-- The center detects unitarizability, in arbitrary object and morphism universes. -/
theorem center_iff :
    Nonempty (UnitaryModel (Center C)) ↔ Nonempty (UnitaryModel C) :=
  ⟨of_center, center⟩

end GradedHilbert.UnitaryModel

theorem HaveEquivalentCenters.unitaryModel_iff (h : HaveEquivalentCenters ℂ C D) :
    Nonempty (UnitaryModel C) ↔ Nonempty (UnitaryModel D) := by
  rw [← UnitaryModel.center_iff, ← UnitaryModel.center_iff (C := D)]
  exact h.center_unitaryModel_iff

/-- Unitarizability is invariant under categorical Morita equivalence. -/
theorem AreCategoricallyMoritaEquivalent.unitaryModel_iff
    (h : AreCategoricallyMoritaEquivalent.{w,v} ℂ C D) :
    Nonempty (UnitaryModel C) ↔ Nonempty (UnitaryModel D) :=
  h.equivalentCenters.unitaryModel_iff

end CatLib
