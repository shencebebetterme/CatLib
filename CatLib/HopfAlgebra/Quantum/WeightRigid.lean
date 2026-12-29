/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:50:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightAbelian
public import CatLib.HopfAlgebra.Quantum.WeightMonoidal
public import CatLib.HopfAlgebra.Quantum.WeightDual
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory

/-! # Rigidity of integrally graded representations

Both contragredients carry the negative grading. Their evaluation and
coevaluation maps lift the exact pairings of finite-dimensional representations.
The composite forgetful functor to vector spaces gives local finiteness and
identifies the endomorphisms of the unit with the base field.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] [CharZero k] {D : Datum k ι}

/-- The graded contragredient with the antipode action. -/
def dual (X : WeightModule D) : WeightModule D :=
  ⟨FiniteModuleRep.dual X.obj, X.Index, X.p.dual⟩

/-- The graded contragredient with the inverse-antipode action. -/
def inverseDual (X : WeightModule D) : WeightModule D :=
  ⟨FiniteModuleRep.inverseDual (hasBijectiveAntipode D) X.obj, X.Index, X.p.inverseDual⟩

/-- The two triangle identities can be checked after forgetting the grading. -/
@[instance_reducible]
def liftExactPairing (X Y : WeightModule D) [e : ExactPairing X.obj Y.obj]
    (ev : (Y.p.tensor X.p).Preserves (WeightBasis.unit D) (ε_ X.obj Y.obj))
    (coev : (WeightBasis.unit D).Preserves (X.p.tensor Y.p) (η_ X.obj Y.obj)) :
    ExactPairing X Y where
  evaluation' := homMk _ ev
  coevaluation' := homMk _ coev
  coevaluation_evaluation' := by
    apply hom_ext
    change (𝟙 Y.obj ⊗ₘ η_ X.obj Y.obj) ≫ (α_ _ _ _).inv ≫ (ε_ X.obj Y.obj ⊗ₘ 𝟙 Y.obj) =
      (ρ_ Y.obj).hom ≫ (λ_ Y.obj).inv
    simp
  evaluation_coevaluation' := by
    apply hom_ext
    change (η_ X.obj Y.obj ⊗ₘ 𝟙 X.obj) ≫ (α_ _ _ _).hom ≫ (𝟙 X.obj ⊗ₘ ε_ X.obj Y.obj) =
      (λ_ X.obj).hom ≫ (ρ_ X.obj).inv
    simp

/-- Both duals use the exact pairing of the underlying representations. -/
instance rigidCategory : RigidCategory (WeightModule D) where
  rightDual X := {
    rightDual := dual X
    exact := liftExactPairing X (dual X) (e := FiniteModuleRep.exactPairing X.obj)
      X.p.dualEvaluation_preserves X.p.dualCoevaluation_preserves }
  leftDual X := {
    leftDual := inverseDual X
    exact := liftExactPairing (inverseDual X) X
        (e := FiniteModuleRep.inverseExactPairing (hasBijectiveAntipode D) X.obj)
        X.p.inverseEvaluation_preserves X.p.inverseCoevaluation_preserves }

@[simp] theorem rightDual_obj (X : WeightModule D) : (Xᘁ).obj = FiniteModuleRep.dual X.obj := rfl

@[simp] theorem leftDual_obj (X : WeightModule D) :
    (ᘁX).obj = FiniteModuleRep.inverseDual (hasBijectiveAntipode D) X.obj := rfl

variable (D)

/-- Forgetting first the grading, then the action, gives a fiber functor. -/
theorem isFiberFunctor :
    IsFiberFunctor k (forget D ⋙ FiniteModuleRep.forget k (Specialized D)) where
  faithful := inferInstance
  linear := inferInstance
  preservesFiniteLimits := inferInstance
  preservesFiniteColimits := inferInstance
  finite := fun X => X.obj.finite

instance locallyFinite : LocallyFinite k (WeightModule D) :=
  IsFiberFunctorBase.locallyFinite (isFiberFunctor D)

instance isTensorCategory : IsTensorCategory k (WeightModule D) where
  unit_scalars := IsFiberFunctorBase.unit_scalars (isFiberFunctor D)

/-- Finite-dimensional integrally graded representations form a tensor category. -/
abbrev tensorCategory : TensorCategory k (WeightModule D) :=
  TensorCategory.ofExisting k _

end CatLib.QuantumGroup.Lusztig.WeightModule
