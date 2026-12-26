/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 01:12:25 +08:00
-/
module
public import CatLib.FusionCategory.Center.Pairing

public import CatLib.TensorCategory.Center.RelativeRigid

/-! # Lifting a specified left dual to the center

The braiding makes the central right dual into a left dual. To compute
antipodes it is useful to lift a *specified* left dual of the underlying
object, keeping its cup and cap unchanged. Apply the relative-center
construction to the identity functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Equip a given left dual with the half-braiding induced by the pairing. -/
def liftLeftDual (Z : Center C) (D : C) [e : ExactPairing D Z.1] : Center C := by
  let A := (RelativeCenter.restrict (𝟭 C)).obj Z
  letI : ExactPairing D A.1 := e
  exact (RelativeCenter.equivIdentity C).inverse.obj ⟨D, A.2.leftDual D⟩

@[simp] theorem liftLeftDual_fst (Z : Center C) (D : C) [ExactPairing D Z.1] :
    (liftLeftDual Z D).1 = D := rfl

/-- The lifted left dual retains the given evaluation and coevaluation. -/
@[instance_reducible] def centerLeftPairing (Z : Center C) (D : C) [e : ExactPairing D Z.1] :
    ExactPairing (liftLeftDual Z D) Z := by
  let A := (RelativeCenter.restrict (𝟭 C)).obj Z
  letI : ExactPairing D A.1 := e
  let E := RelativeCenter.leftPairing A D
  exact Center.liftPairing _ _ e (fun U => E.coevaluation'.comm U)
    (fun U => E.evaluation'.comm U)

/-- The left dual over an ambient choice, for computations using that choice. -/
@[instance_reducible] def ambientLeftDual (Z : Center C) [HasLeftDual Z.1] :
    HasLeftDual Z where
  leftDual := liftLeftDual Z (ᘁZ.1 : C)
  exact := centerLeftPairing Z _

end CatLib.FusionCenter
