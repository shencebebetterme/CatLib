/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:25:40 +08:00
-/
import CatLib.FusionCategory.Sphericalization.Equivariantization

/-! The canonical order-two action and equivalence, with the group in the field universe. -/

noncomputable section
universe u v w
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
open CatLib.SphericalCover CatLib.FusionCenter.CanonicalCover

attribute [local instance] CategoricalGroupAction.trivial
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type v) [Category.{w} C] [FusionCategory k C]

example : Cover k C ≌ EquivariantObject CoverGroup.{u} C := equivariantizationEquivalence k C
example :
    letI := CanonicalCover.monoidal (C := C) k
    letI := tensorAction k C
    (equivariantizationEquivalence k C).functor.Monoidal := equivariantizationMonoidal k C

example : Fintype.card CoverGroup.{u} = 2 := by decide

#print axioms SphericalCover.squareMonoidalAction
#print axioms SphericalCover.squareEquivalence
#print axioms CanonicalCover.equivariantizationMonoidal
#print axioms CanonicalCover.equivariantizationLinear
#print axioms CanonicalCover.equivariantizationForgetIso
