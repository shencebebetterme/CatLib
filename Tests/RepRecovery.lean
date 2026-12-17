/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:04:24 +08:00
-/
import CatLib.TensorCategory.Equivariantization.RepLinear
import CatLib.TensorCategory.Deequivariantization.RepRecovery
import CatLib.TensorCategory.Deequivariantization.RecoveryFusion

/-! The actual image of `kᴳ` recovers the action, including its monoidal comparisons. -/

open CategoryTheory MonoidalCategory CatLib CategoricalGroupAction EquivariantObject
open Deequivariantization
open scoped CentralMonObj MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
noncomputable section

universe u
variable (k G : Type u) [Field k] [Group G] [Fintype G] (C : Type*) [Category* C]
  [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

local notation "K" => RegularRep.functor k G C
local notation "a" => RegularRep.frame k G C
local notation "L" => (K) ⋙ Center.forget (EquivariantObject G C)

example : algebra (L) ≅ regularAlgebra G C := (a).regularAlgebraIso

example :
    letI := Deequivariantization.action (L)
    ModuleEquivalence (Discrete G) C (Modules (L)) :=
  (a).equivariantRecovery

example (g : G) :
    letI := Deequivariantization.action (L)
    letI := moduleTensor (K)
    letI := tensorAction (K)
    letI := (a).recoveryMonoidal
    (lineatorIso (a).equivariantRecovery.toFunctor g).hom.IsMonoidal :=
  (a).recovery_lineator_monoidal g

#print axioms CatLib.EquivariantObject.RepFrame.regularAlgebraIso
#print axioms CatLib.EquivariantObject.RepFrame.regularIso_central
#print axioms CatLib.EquivariantObject.RepFrame.regularIso_translate
#print axioms CatLib.CategoricalGroupAction.lineatorIso_comp_monoidal
#print axioms CatLib.EquivariantObject.RepFrame.equivariantRecovery
#print axioms CatLib.EquivariantObject.RepFrame.recovery_linear
#print axioms CatLib.EquivariantObject.RepFrame.recoveryMonoidal
#print axioms CatLib.EquivariantObject.RepFrame.recovery_lineator_monoidal
