/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:55:49 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.BalancedComparison
public import CatLib.CategoryTheory.Monoidal.Duality.Evaluation

/-! # Rigid duals and the tautological pivot for the signed cover -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib
open CatLib.FusionCenter
open CatLib.SphericalCover (involution ofInvolution involution_sq isoMk)
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The canonical normalized lift of an arbitrary object. -/
def lift (X : C) : NormalizedLift X ((SphericalCover.fourthSquare (comparison (C := C))).app X) :=
  ⟨(comparison (C := C)).app X, (SphericalCover.fourthSquare_hom _ _).symm⟩

theorem lift_unit : (lift C (𝟙_ C)).1.hom = (doubleDualUnit (C := C)).hom := comparison_unit

/-- The signed cover, before choosing a pivot on the base. -/
abbrev Cover := SphericalCover (SphericalCover.fourthSquare (comparison (C := C)))

@[instance_reducible] def monoidal : MonoidalCategory (Cover C) :=
  SphericalCover.coverMonoidal (fourthDual_monoidal (C := C)) (lift C (𝟙_ C)) (Iso.ext (lift_unit C))

@[instance_reducible] def abelian : Abelian (Cover C) := SphericalCover.coverAbelian (comparison (C := C))

attribute [local instance] monoidal abelian

/-- Forgetting the sign is strong monoidal with identity structural maps. -/
@[instance_reducible] def forgetMonoidal :
    (SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))).Monoidal :=
  SphericalCover.forgetMonoidal (fourthDual_monoidal (C := C)) (lift C (𝟙_ C)) (Iso.ext (lift_unit C))


/-- The chosen right dual in the spherical cover. -/
def rightDual (A : Cover C) : Cover C :=
  let p := comparison (C := C)
  let u := involution p A
  ofInvolution p (A.objᘁ : C) (rightAdjointMate u) (by
    rw [← comp_rightAdjointMate, involution_sq, rightAdjointMate_id])

/-- Its lift component is exactly the inverse transpose. -/
theorem rightDual_component (A : Cover C) :
    (rightDual C A).lift.1.hom = rightAdjointMate A.lift.1.inv := by
  let p := comparison (C := C)
  let u := involution p A
  have invEq : A.lift.1.inv = p.inv.app A.obj ≫ u := by
    apply (cancel_epi A.lift.1.hom).mp
    rw [Iso.hom_inv_id, ← Category.assoc]
    exact (involution_sq p A).symm
  change rightAdjointMate u ≫ p.hom.app (A.objᘁ : C) = rightAdjointMate A.lift.1.inv
  rw [invEq, comp_rightAdjointMate, show p.hom.app (A.objᘁ : C) = _ from comparison_mate A.obj]

/-- The ambient cups and caps are morphisms of the normalized lifts and give
the two triangle identities in the cover. -/
@[instance_reducible] def rightDualPairing (A : Cover C) : ExactPairing A (rightDual C A) where
  coevaluation' := ⟨η_ A.obj (A.objᘁ), by
    change η_ A.obj (A.objᘁ) ≫ (A.lift.1.hom ⊗ₘ (rightDual C A).lift.1.hom) ≫ _ =
      (lift C (𝟙_ C)).1.hom ≫ _
    rw [rightDual_component, lift_unit]
    exact lift_dual_cup A.lift.1⟩
  evaluation' := ⟨ε_ A.obj (A.objᘁ), by
    change ε_ A.obj (A.objᘁ) ≫ (lift C (𝟙_ C)).1.hom =
      (((rightDual C A).lift.1.hom ⊗ₘ A.lift.1.hom) ≫ _) ≫ _
    rw [rightDual_component, lift_unit]
    exact FusionCenter.lift_dual_cap A.lift.1⟩
  evaluation_coevaluation' := Subtype.ext (ExactPairing.evaluation_coevaluation A.obj (A.objᘁ))
  coevaluation_evaluation' := Subtype.ext (ExactPairing.coevaluation_evaluation A.obj (A.objᘁ))

@[instance_reducible] def coverRightRigid : RightRigidCategory (Cover C) where
  rightDual A := {rightDual := rightDual C A, exact := rightDualPairing C A}

attribute [local instance] coverRightRigid

/-- Every lift is canonically isomorphic to its second right dual. -/
def bidualIso (A : Cover C) : A ≅ (doubleDual (Cover C)).obj A :=
  isoMk A.lift.1 (by
    have e : (rightDual C A).lift.1 = (dualIso A.lift.1).symm :=
      Iso.ext (rightDual_component C A)
    change A.lift.1.hom ≫ (rightDual C (rightDual C A)).lift.1.hom =
      A.lift.1.hom ≫ (doubleDual C).map A.lift.1.hom
    rw [rightDual_component, e]
    rfl)

/-- A right dual is also a left dual, using the bidual comparison. -/
@[instance_reducible] def coverRigid : RigidCategory (Cover C) where
  rightDual := (coverRightRigid C).rightDual
  leftDual A := {
    leftDual := rightDual C A
    exact := @exactPairingCongrRight (Cover C) _ _ (rightDual C A) A
      (rightDual C (rightDual C A)) (rightDualPairing C (rightDual C A)) (bidualIso C A) }

attribute [local instance] coverRigid

/-- Transposing an equivariant map is transposing its ambient map. -/
theorem rightMate_val {A B : Cover C} (f : A ⟶ B) :
    (rightAdjointMate f).1 = rightAdjointMate f.1 := rfl

theorem doubleDual_map_val {A B : Cover C} (f : A ⟶ B) :
    ((doubleDual (Cover C)).map f).1 = (doubleDual C).map f.1 := rfl

/-- The double-dual tensor comparison in the cover forgets to the comparison
in the base category. -/
theorem doubleDualTensor_val (A B : Cover C) :
    (doubleDualTensor A B).hom.1 = (doubleDualTensor A.obj B.obj).hom := rfl

/-- The lift on each object is its component of the pivotal isomorphism. -/
def coverPivotal : PivotalStructure (Cover C) where
  iso := NatIso.ofComponents (bidualIso C) fun f => Subtype.ext f.2
  tensor A B := Subtype.ext (by
    change (A.lift.1.hom ⊗ₘ B.lift.1.hom) ≫ (doubleDualTensor A.obj B.obj).hom =
      (A.lift.1.hom ⊗ₘ B.lift.1.hom) ≫ (doubleDualTensor A B).hom.1
    rw [doubleDualTensor_val])

/-- The forgetful functor takes the pivot trace to the base trace of the chosen
double-dual component. -/
theorem coverPivotal_dim_val (A : Cover C) :
    ((coverPivotal C).dim A).asHom.1 = (leftQuantumTrace A.lift.1.hom).asHom := rfl

end CatLib.BalancedCover

-- Historical declaration names used by the paper readers.
namespace CatLib.RankFour.DualPairCover
export CatLib.BalancedCover (lift lift_unit Cover monoidal abelian forgetMonoidal rightDual
  rightDual_component rightDualPairing coverRightRigid bidualIso coverRigid
  rightMate_val doubleDual_map_val doubleDualTensor_val coverPivotal
  coverPivotal_dim_val)
end CatLib.RankFour.DualPairCover
