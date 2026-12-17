/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:32:26 +08:00
-/
module

import CatLib.TensorCategory.Crossed.Nondegenerate

/-! # Client tests for a crossed braiding and its gauging

These use the categorical monodromy, the induced tensor unit and the actual
braided structures on the neutral and equivariant categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CatLib CatLib.EquivariantObject
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  {γ : FusionGrading k C G} (B : CrossedBraiding γ)

example (X Y : EquivariantObject G C) {g : G} (h : γ.component k C g X.obj) :
    letI := B.gauging
    (β_ X Y).hom.hom = (B.cross h Y.obj).hom ≫ (Y.u g).hom ▷ X.obj := by
  rw [B.gauging_hom, B.exchange_homogeneous h, B.withIso_hom]

variable [Finite G]

example (X : EquivariantObject G C) :
    letI := B.gauging
    Centralizes X ((induction G C).obj (𝟙_ C)) ↔ γ.component k C 1 X.obj :=
  ⟨B.neutral_of_centralizes_regular X, fun h =>
    B.centralizes_of_neutral_of_units _ _ h CrossedBraiding.regular_units⟩

variable [CharZero k]

example (g : G) (missing : ∀ i, γ.degree i ≠ g) :
    letI := B.gauging
    ¬ IsMugerNondegenerate (EquivariantObject G C) := by
  intro nd
  obtain ⟨i,hi⟩ := (B.gauging_nondegenerate_iff.mp nd).1 g
  exact missing i hi

example (faithful : γ.IsFaithful)
    (nd : letI := B.neutralBraided
          IsMugerNondegenerate (γ.Component 1)) :
    letI := B.gauging
    IsMugerNondegenerate (EquivariantObject G C) :=
  B.gauging_nondegenerate_iff.mpr ⟨faithful,nd⟩

#print axioms CatLib.CrossedBraiding.gauging
#print axioms CatLib.CrossedBraiding.centralizer_unitClasses
#print axioms CatLib.CrossedBraiding.gauged_mugerCenter_sup_iff
#print axioms CatLib.CrossedBraiding.gauging_nondegenerate_iff
