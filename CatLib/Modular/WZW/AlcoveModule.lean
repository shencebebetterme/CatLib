/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:39:59 +08:00
-/
module

public import CatLib.Modular.WZW.ClassicalHighest
public import CatLib.Modular.WZW.ExceptionalRealizable
public import CatLib.Modular.WZW.G2Realizable
public import CatLib.Modular.WZW.F4Realizable
public import CatLib.Modular.WZW.E8Wedge
public import CatLib.Modular.WZW.E8Contraction
public import CatLib.HopfAlgebra.Quantum.IntegralWeight

/-! # Simple highest modules for every WZW label

Each integrable weight gives a finite-dimensional graded simple module
with its full integral toral character. Its universal highest module maps
onto it. Distinct alcove weights give nonisomorphic modules. The ambient
weight category has not been quotiented by negligible maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false

theorem DynkinType.realizable_fundamental_E₈ (k : ℕ) (i : Fin 8) :
    Realizable (E₈.quantumDatum k) (Pi.single i 1) := by
  fin_cases i
  · exact E8Adjoint.realizable_zero k
  · exact E8Adjoint.realizable_one k
  · exact E8Adjoint.realizable_two k
  · exact E8Adjoint.realizable_three k
  · exact E8Adjoint.realizable_four k
  · exact E8Adjoint.realizable_five k
  · exact E8Adjoint.realizable_six k
  · exact E8Adjoint.realizable_seven k

namespace Weight
variable {t : DynkinType} {k : ℕ}

theorem realizable_E₈ (a : Weight .E₈ k) : Realizable (DynkinType.E₈.quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i _ => DynkinType.realizable_fundamental_E₈ k i

variable (a : Weight t k)

/-- Every alcove label occurs at the top of a finite graded representation. -/
theorem realizable : Realizable (t.quantumDatum k) a.val := by
  cases t with
  | A | B | C | D => exact a.realizable_classical trivial
  | E₆ => exact a.realizable_E₆
  | E₇ => exact a.realizable_E₇
  | E₈ => exact a.realizable_E₈
  | F₄ => exact a.realizable_F₄
  | G₂ => exact a.realizable_G₂

theorem highestVector_ne_zero : a.highestVector ≠ 0 :=
  a.realizable.highestVector_ne_zero

/-- The distinguished simple module of an integrable highest weight. -/
abbrev alcoveModule : t.WeightModules k :=
  a.realizable.integralSimpleModule a.coord_factorial_ne_zero

/-- Its chosen highest vector. -/
abbrev alcoveVector : a.alcoveModule.obj.V := a.simpleVector a.realizable

theorem alcoveVector_highest : GradedHighest a.val a.alcoveModule a.alcoveVector :=
  a.simpleVector_highest a.realizable

theorem alcoveModule_integral : a.alcoveModule.HasIntegralWeights :=
  a.alcoveVector_highest.hasIntegralWeights a.coord_factorial_ne_zero

/-- The universal highest module surjects onto the corresponding finite simple. -/
abbrev alcoveProjection : a.highestQuotient ⟶ a.alcoveModule.obj.asModuleRep :=
  a.simpleProjection a.realizable

theorem alcoveProjection_surjective :
    Function.Surjective (ModuleRep.linear a.alcoveProjection).hom :=
  a.simpleProjection_surjective a.realizable

theorem alcoveModule_iso_iff (b : Weight t k) :
    Nonempty (a.alcoveModule ≅ b.alcoveModule) ↔ a = b :=
  a.simpleModule_iso_iff a.realizable b.realizable

theorem alcoveModule_hom_eq_zero {b : Weight t k} (hne : a ≠ b)
    (f : a.alcoveModule ⟶ b.alcoveModule) : f = 0 :=
  a.simpleModule_hom_eq_zero a.realizable b.realizable hne f

/-- All alcove labels embed into the simple classes before semisimplification. -/
def alcoveClasses (t : DynkinType) (k : ℕ) : Weight t k ↪ SimpleClass (t.WeightModules k) where
  toFun a := SimpleClass.of a.alcoveModule
  inj' a b e := (a.alcoveModule_iso_iff b).mp (SimpleClass.of_eq_iff.mp e)

end Weight
end CatLib.WZW
