/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:00:02 +08:00
-/
import CatLib.TensorCategory.Equivariantization.StabilizerExtension

/-! EGNO 4.15.8–9. The lift group, the stabilizer projection and the weight-one action. -/

open CategoryTheory CatLib CatLib.CategoricalGroupAction
open CatLib.CategoricalGroupAction.StabilizerLift
noncomputable section

variable (k G : Type*) [Field k] [Group G] {C : Type*} [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] (X : C)

example : Group (StabilizerLift G X) := inferInstance

example [Simple X] : Function.Surjective (proj G X) := proj_surjective G X

example (r : kˣ) : (scalar k G X r).iso.hom = (↑(r⁻¹) : k) • (oneIso G C).hom.app X :=
  scalar_iso_hom k G X r

variable [∀ g : G, (act C g).Linear k] (Y : EquivariantObject G C)

example (r : kˣ) (a : StabilizerLift G X) : scalar k G X r * a = a * scalar k G X r := by
  rw [scalar_mul, mul_scalar]

example : Representation k (StabilizerLift G X) (X ⟶ Y.obj) :=
  multiplicityRepresentation k X Y

example (r : kˣ) (f : X ⟶ Y.obj) :
    multiplicityRepresentation k X Y (scalar k G X r) f = (r : k) • f :=
  multiplicityRepresentation_scalar k X Y r f

example [LocallyFinite k C] : FiniteDimensional k (X ⟶ Y.obj) := inferInstance

#print axioms StabilizerLift.ext_inv
#print axioms StabilizerLift.assoc
#print axioms StabilizerLift.right_unit
#print axioms StabilizerLift.right_inv
#print axioms StabilizerLift.proj
#print axioms StabilizerLift.proj_surjective
#print axioms StabilizerLift.scale
#print axioms StabilizerLift.scalar
#print axioms StabilizerLift.scalar_mul
#print axioms StabilizerLift.mul_scalar
#print axioms StabilizerLift.multiplicityMap
#print axioms StabilizerLift.multiplicityRepresentation
#print axioms StabilizerLift.multiplicityRepresentation_apply
#print axioms StabilizerLift.multiplicityRepresentation_scalar
