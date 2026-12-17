/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:27:12 +08:00
-/
import CatLib.TensorCategory.GroupRingCategorification

/-! EGNO 4.10.3 with the arbitrary-rank correction to Definition 4.10.1. -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

noncomputable section

variable (k : Type*) [Field k] {G : Type*} [Group G] {C : Type*}
  [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [SemisimpleMultitensorCategory k C]

variable (T : Categorification (groupRingBased G) k C)

example : (T.indices 1).rep ≅ 𝟙_ C := T.groupRingUnitIso

example (g h : G) : (T.indices g).rep ⊗ (T.indices h).rep ≅ (T.indices (g * h)).rep :=
  T.groupRingMulIso g h

example (g : G) : (T.indices g⁻¹).rep ≅ (T.indices g).repᘁ :=
  T.groupRingDualIso g

example : Categorification.ofGroupRing k T.indices T.groupRingUnitIso T.groupRingMulIso = T :=
  Categorification.ext_indices rfl

variable (e : G ≃ SimpleClass C) (u : (e 1).rep ≅ 𝟙_ C)
  (m : ∀ g h, (e g).rep ⊗ (e h).rep ≅ (e (g * h)).rep)

example : (Categorification.ofGroupRing k e u m).indices = e := rfl

example (g : G) :
    (Categorification.ofGroupRing k e u m).ringEquiv (MonoidAlgebra.single g 1) =
      GrothendieckRing.of (e g).rep :=
  (Categorification.ofGroupRing k e u m).on_basis g

example : (Categorification.groupRingEquiv k G C T).val = T.indices := rfl

#print axioms CatLib.ObjectCompositionSeries.iso_of_factors_singleton
#print axioms CatLib.GrothendieckRing.iso_of_eq_simple
#print axioms CatLib.Categorification.ext_indices
#print axioms CatLib.Categorification.groupRingUnitIso
#print axioms CatLib.Categorification.groupRingMulIso
#print axioms CatLib.Categorification.groupRingDualIso
#print axioms CatLib.Categorification.ofGroupRing
#print axioms CatLib.Categorification.groupRingEquiv
