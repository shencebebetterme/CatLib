/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:29:00 +08:00
-/
import CatLib.TensorCategory.Crossed.RepresentationEmbedding

open CategoryTheory CatLib
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)

noncomputable example : letI := B.gauging; (CrossedBraiding.gaugedRep k G C).Braided :=
  B.gaugedRepBraided

#print axioms CrossedBraiding.gauging_rep_hom
#print axioms CrossedBraiding.gaugedRepBraided
#print axioms CrossedBraiding.gaugedRepFullyFaithful

