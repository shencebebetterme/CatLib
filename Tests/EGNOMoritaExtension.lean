/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:25:24 +08:00
-/
import CatLib.FusionCategory.Grading.MoritaExtension

open CatLib CategoryTheory MonoidalCategory
open scoped Classical
noncomputable section
attribute [local instance] FusionGrading.neutralFusionCategory

universe u v w t
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading k C G)
    {D : Type*} [Category* D] [FusionCategory k D]

-- The original group is retained and the neutral block is identified
-- by a linear tensor equivalence, with no presentation data supplied.
example (faithful : γ.IsFaithful)
    (mor : AreCategoricallyMoritaEquivalent.{t,v} k (γ.Component 1) D) :
    ∃ B : FusionModel.{max u v,v,w} k,
      AreCategoricallyMoritaEquivalent.{max u v,v} k C B.carrier ∧
      letI := SimpleClass.fintype k B.carrier
      ∃ δ : FusionGrading k B.carrier G, δ.IsFaithful ∧
        ∃ e : D ≌ δ.Component 1, Nonempty e.functor.Monoidal ∧ e.functor.Linear k :=
  γ.exists_morita_extension faithful mor

#print axioms AreCategoricallyMoritaEquivalent.exists_connected_presentation
#print axioms FusionGrading.exists_morita_extension
