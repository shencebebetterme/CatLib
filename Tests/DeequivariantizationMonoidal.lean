/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:57:45 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.RecoveryMonoidal
import CatLib.TensorCategory.Deequivariantization.DescentMonoidal

/-! # Clients for both tensor equivalences

These tests use the actual module tensor products, then equip each
quasi-inverse with the adjoint tensor structure. The final typeclass
checks verify compatibility of the units and counits.
-/

noncomputable section
open CatLib CategoryTheory MonoidalCategory

section
open EquivariantObject
open scoped CentralMonObj
variable (G C : Type*) [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]
  [MonoidalPreadditive C]

example (X Y : C) :
    (recovery G C).functor.obj X ⊗ (recovery G C).functor.obj Y ≅
      (recovery G C).functor.obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (recovery G C).functor X Y

example :
    letI := (recovery G C).inverseMonoidal
    (recovery G C).IsMonoidal := by
  let := (recovery G C).inverseMonoidal
  infer_instance

example (X Y : C) :
    CentralMonObj.tensorQuotient ((inducedModules G C).obj X) ((inducedModules G C).obj Y) ≫
      (inducedModulesTensorator G C X Y).f = inductionTensorator G C X Y :=
  quotient_inducedModulesTensorator G C X Y
end

section
open Deequivariantization
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
  {C : Type*} [Category* C] [FusionCategory k C]
  (J : FDRep k G ⥤ Center C) [J.Braided] [J.Additive]

local notation "U" => (J ⋙ Center.forget C)

example :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    letI := (centralRecovery J).inverseMonoidal
    (centralRecovery J).IsMonoidal := by
  let := moduleTensor J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  let := (centralRecovery J).inverseMonoidal
  infer_instance

example (X Y : C) :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    (centralRecovery J).functor.obj X ⊗ (centralRecovery J).functor.obj Y ≅
      (centralRecovery J).functor.obj (X ⊗ Y) :=
  letI := moduleTensor J
  letI := action (U)
  letI := tensorAction J
  letI := centralRecoveryMonoidal J
  Functor.Monoidal.μIso (centralRecovery J).functor X Y
end

#print axioms CatLib.CentralMonObj.monoidal
#print axioms CatLib.CentralMonObj.freeMonoidal
#print axioms CatLib.EquivariantObject.recoveryMonoidal
#print axioms CatLib.GaloisAlgebra.monoidalAction
#print axioms CatLib.GaloisAlgebra.comparisonMonoidal
#print axioms CatLib.GaloisAlgebra.descentMonoidal
#print axioms CatLib.Deequivariantization.centralRecoveryMonoidal
