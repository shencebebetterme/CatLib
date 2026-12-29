/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:22:37 +08:00
-/
module

public import CatLib.TemperleyLieb.Juxtaposition
public import CatLib.CategoryTheory.Semisimple.MatrixGenerators
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # The additive completion of the Jones–Wenzl quotient

Finite matrices provide the required missing sums. The resulting
category is already idempotent complete. Its equivalences with the
tilting quotient and the recoupled model admit natural comparisons of
the binary tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory SlTwo QuantumSL2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (ℓ : ℕ)
local notation "δ" => loopValue ℓ
local notation "C" => CategoryTheory.Quotient (karoubiNegligibleRel ℂ δ)
local notation "J" => Mat_.embedding (C)
local notation "W" => SchurGenerators.matrices (jwGenerators ℓ)

/-- The additive envelope of the semisimplified Karoubi category. -/
abbrev Completion := Mat_ (C)

theorem completion_idempotentComplete : IsIdempotentComplete (Completion ℓ) := by
  let := (W).additiveAbelian
  infer_instance

/-- The equivalence extending the multiplicity realization. -/
abbrev su2Equivalence : Completion ℓ ≌ SU2 ℓ := (W).comparison

instance : (su2Equivalence ℓ).functor.Additive :=
  inferInstanceAs (W).comparison.functor.Additive

instance : (su2Equivalence ℓ).functor.Linear ℂ :=
  inferInstanceAs ((W).comparison.functor.Linear ℂ)

def su2Restriction : (J) ⋙ (su2Equivalence ℓ).functor ≅ toSU2 ℓ := by
  letI : (toSU2 ℓ).Additive := inferInstanceAs (slTwoFunctor ℓ).Additive
  letI : (toSU2 ℓ).Linear ℂ := inferInstanceAs ((slTwoFunctor ℓ).Linear ℂ)
  exact (jwGenerators ℓ).extendIso _ _ fun i => (W).comparison_obj i ≪≫ (lineIso ℓ i).symm

def su2EquivalenceUnit : 𝟙_ (SU2 ℓ) ≅ (su2Equivalence ℓ).functor.obj (𝟙_ (Completion ℓ)) :=
  su2UnitIso ℓ ≪≫ (su2Restriction ℓ).symm.app _

def su2EquivalenceTensor (pos : 0 < ℓ) :
    curriedTensorPre (su2Equivalence ℓ).functor ≅ curriedTensorPost (su2Equivalence ℓ).functor :=
  (jwGenerators ℓ).matrixTensorComparison _ (su2Restriction ℓ) (su2TensorIso ℓ pos)

variable {ℓ} {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))

/-- Every object of the tilting quotient is represented after taking sums. -/
abbrev tiltingEquivalence : Completion ℓ ≌ Tilting.Quotient q :=
  (su2Equivalence ℓ).trans (Weyl.su2 h).symm

instance : (tiltingEquivalence h).functor.Additive := by
  let : (Weyl.su2 h).functor.Additive := inferInstanceAs (Weyl.generators h).comparison.functor.Additive
  exact inferInstanceAs ((su2Equivalence ℓ).functor ⋙ (Weyl.su2 h).inverse).Additive

instance : (tiltingEquivalence h).functor.Linear ℂ := by
  let : (Weyl.su2 h).functor.Linear ℂ := inferInstanceAs ((Weyl.generators h).comparison.functor.Linear ℂ)
  exact inferInstanceAs (((su2Equivalence ℓ).functor ⋙ (Weyl.su2 h).inverse).Linear ℂ)

def tiltingRestriction : (J) ⋙ (tiltingEquivalence h).functor ≅ tiltingFunctor h :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (su2Restriction ℓ) (Weyl.su2 h).inverse

variable [TensorStable (Tilting.qtrace q).relation]

def tiltingEquivalenceUnit : 𝟙_ (Tilting.Quotient q) ≅
    (tiltingEquivalence h).functor.obj (𝟙_ (Completion ℓ)) :=
  tiltingUnitIso h ≪≫ (tiltingRestriction h).symm.app _

def tiltingEquivalenceTensor (pos : 0 < ℓ) :
    curriedTensorPre (tiltingEquivalence h).functor ≅ curriedTensorPost (tiltingEquivalence h).functor :=
  (jwGenerators ℓ).matrixTensorComparison _ (tiltingRestriction h) (tiltingTensorIso h pos)

end CatLib.TemperleyLieb
