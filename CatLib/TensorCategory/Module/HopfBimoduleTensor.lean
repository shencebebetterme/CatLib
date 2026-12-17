/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:15:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimodule
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # The two tensor equivalences of EGNO 7.18.5

The comparison with `[1,−]` transports the associator and both unitors.
The kernel formula and the order of composition are given in `HopfBimoduleKernel`.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteTensorCategory k C] [FiniteTensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))
variable (ex : IsExactModuleAction E C) (J : C × C ⥤ E)
  (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)
local notation "K" => comparisonEquivalence h ex J e
local notation "B" => Modules h

/-- The product on Hopf bimodules induced by tensoring on the left. -/
@[instance_reducible] def monoidalCategory : MonoidalCategory B := Monoidal.transport K

/-- The internal Hom comparison is strong monoidal. -/
@[instance_reducible] def comparisonMonoidal :
    letI := monoidalCategory h ex J e
    (comparison h).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported K).functor.Monoidal

/-- Its quasi-inverse is strong monoidal. -/
@[instance_reducible] def inverseMonoidal :
    letI := monoidalCategory h ex J e
    (K).inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported K).inverse.Monoidal

/-- EGNO 7.18.5(a). The category of Hopf bimodules is finite tensor. -/
@[instance_reducible] def finiteTensorCategory : FiniteTensorCategory k B := by
  let := monoidalCategory h ex J e
  let : (K).functor.Linear k := comparison_linear h
  let : (K).inverse.Linear k := ModuleAdjunction.rightAdjoint_kLinear k (K).toAdjunction
  let : (K).inverse.Monoidal := inverseMonoidal h ex J e
  let : (K).inverse.Additive := Functor.additive_of_preserves_binary_products _
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (endAlgebra (h (𝟙_ C))).X
  let : RigidCategory B := rigidCategoryOfEquivalence (K).symm.toAdjunction
  let := monoidalPreadditive_of_faithful (K).inverse
  let := MonoidalLinear.ofFaithful k (K).inverse
  let : IsMultitensorCategory k B := {}
  let : IsTensorCategory k B := {
    unit_scalars := (bijective_algebraMap_end_map_iff k (K).functor (K).fullyFaithfulFunctor
      (𝟙_ C)).mpr (IsTensorCategory.unit_scalars (k := k) (C := C)) }
  exact FiniteTensorCategory.ofExisting k _

/-- The first free-module functor is strong monoidal. -/
@[instance_reducible] def leftMonoidal :
    letI := monoidalCategory h ex J e
    (freeLeft h J).Monoidal :=
  letI := monoidalCategory h ex J e
  letI := comparisonMonoidal h ex J e
  Functor.Monoidal.transport (freeLeftIso h J e).symm

/-- The second free-module functor is strong monoidal. -/
@[instance_reducible] def rightMonoidal :
    letI := monoidalCategory h ex J e
    (freeRight h J).Monoidal :=
  letI := monoidalCategory h ex J e
  letI := comparisonMonoidal h ex J e
  Functor.Monoidal.transport (freeRightIso h J e).symm

include ex e in
/-- The two specified free functors are linear equivalences. -/
theorem freeEquivalences :
    (freeLeft h J).IsEquivalence ∧ (freeLeft h J).Linear k ∧
    (freeRight h J).IsEquivalence ∧ (freeRight h J).Linear k := by
  let : (comparison h).IsEquivalence := (K).isEquivalence_functor
  let := comparison_linear h
  exact ⟨Functor.isEquivalence_of_iso (freeLeftIso h J e).symm,
    Functor.linear_of_iso k (freeLeftIso h J e).symm,
    Functor.isEquivalence_of_iso (freeRightIso h J e).symm,
    Functor.linear_of_iso k (freeRightIso h J e).symm⟩

omit [LinearModuleCategory E C k] in
/-- EGNO 7.18.5(b). This includes the unit equation and diagram (7.56). -/
theorem ρ_isMonoidal :
    letI := monoidalCategory h ex J e
    letI := leftMonoidal h ex J e
    letI := rightMonoidal h ex J e
    (ρ h J e).hom.IsMonoidal := by
  let := monoidalCategory h ex J e
  let := comparisonMonoidal h ex J e
  let := leftMonoidal h ex J e
  let := rightMonoidal h ex J e
  have l : (freeLeftIso h J e).symm.hom.IsMonoidal :=
    Functor.Monoidal.natTransIsMonoidal_of_transport (freeLeftIso h J e).symm
  have r : (freeRightIso h J e).symm.hom.IsMonoidal :=
    Functor.Monoidal.natTransIsMonoidal_of_transport (freeRightIso h J e).symm
  exact inferInstanceAs
    (NatTrans.IsMonoidal ((freeLeftIso h J e).symm.inv ≫ (freeRightIso h J e).symm.hom))

end CatLib.HopfBimodule
