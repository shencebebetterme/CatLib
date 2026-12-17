/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:55:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.GradedLineator
public import CatLib.TensorCategory.Module.RegularMonoidal
public import CatLib.TensorCategory.Module.DualRigidity

/-! # Automatic rigidity for a category of homogeneous objects

Suppose `d (X ⊗ Y) = d X * d Y` and the tensor unit is a retract of some
`B ⊗ U` of degrees `g⁻¹, g` for every `g`. Duals on `d⁻¹(1)` suffice to
make the adjoints of `− ⊗ X` strong module functors. Their values at `𝟙_ A`
are then duals of `X`. This step in graded extension theory uses no additive
or finiteness hypotheses. See Etingof–Nikshych–Ostrik, *Fusion categories
and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ModuleFunctor

set_option backward.isDefEq.respectTransparency false

variable {A G : Type*} [Category* A] [MonoidalCategory A] [Group G]
  (d : A → G) (mul : ∀ X Y : A, d (X ⊗ Y) = d X * d Y)
  (right : ∀ X, d X = 1 → HasRightDual X) (left : ∀ X, d X = 1 → HasLeftDual X)
  (cover : ∀ g : G, ∃ B U : A, d B = g⁻¹ ∧ d U = g ∧ Nonempty (Retract (𝟙_ A) (B ⊗ U)))

/-- From `− ⊗ X ⊣ R`, construct the exact pairing of `X` and `R(𝟙)`.
Only right duals of neutral objects are used. -/
@[instance_reducible] def gradedRightPairing (X : A) {R : A ⥤ A} (a : tensorRight X ⊣ R) :
    ExactPairing X (R.obj (𝟙_ A)) := by
  let P := (regularAction A A).obj X
  let b : P.toFunctor ⊣ R := a
  letI := ModuleAdjunction.rightAdjointLax (C := A) b
  let Q : ModuleFunctor A A A := {
    toFunctor := R
    linear := GradedLineator.strongLax d mul cover R right }
  letI : ExactPairing P Q := ModuleAdjunction.exactPairing (P := P) (Q := Q) b
    (ModuleAdjunction.lineator_counit b)
  letI : ExactPairing ((𝟙_ A) ⊗ X) (R.obj (𝟙_ A)) := exactPairingAtUnit P Q
  exact exactPairingCongrLeft (λ_ X).symm

/-- From `L ⊣ − ⊗ X`, construct the exact pairing of `L(𝟙)` and `X`.
Only left duals of neutral objects are used. -/
@[instance_reducible] def gradedLeftPairing (X : A) {L : A ⥤ A} (a : L ⊣ tensorRight X) :
    ExactPairing (L.obj (𝟙_ A)) X := by
  let Q := (regularAction A A).obj X
  let b : L ⊣ Q.toFunctor := a
  letI := ModuleAdjunction.leftAdjointOplax (C := A) b
  let P : ModuleFunctor A A A := {
    toFunctor := L
    linear := GradedLineator.strongOplax d mul cover L left }
  letI : ExactPairing P Q := ModuleAdjunction.exactPairing (P := P) (Q := Q) b
    (fun Y => (ModuleAdjunction.mate_iff b Y).mp (ModuleAdjunction.unit_colineator b Y))
  letI : ExactPairing (L.obj (𝟙_ A)) ((𝟙_ A) ⊗ X) := exactPairingAtUnit P Q
  exact exactPairingCongrRight (λ_ X).symm

/-- A graded monoidal category with rigid neutral component and unit retracts
in every `A_{g⁻¹} ⊗ A_g` is rigid if every `− ⊗ X` has both adjoints. -/
@[instance_reducible] def gradedRigidCategory
    (adjR : ∀ X : A, (tensorRight X).IsLeftAdjoint)
    (adjL : ∀ X : A, (tensorRight X).IsRightAdjoint) : RigidCategory A where
  rightDual X := by
    let := adjR X
    exact {
      rightDual := (tensorRight X).rightAdjoint.obj (𝟙_ A)
      exact := gradedRightPairing d mul right cover X (Adjunction.ofIsLeftAdjoint _) }
  leftDual X := by
    let := adjL X
    exact {
      leftDual := (tensorRight X).leftAdjoint.obj (𝟙_ A)
      exact := gradedLeftPairing d mul left cover X (Adjunction.ofIsRightAdjoint _) }

end CatLib
