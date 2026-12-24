/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:17:34 +08:00
-/
import papers.P2019_Burciu_Natale_FusionRulesOfEquivariantizations.Main

/-! # Applying the stabilizer formula to equivariant objects -/

open CategoryTheory CatLib CategoricalGroupAction StabilizerLift
open scoped MonoidalCategory

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C G : Type*} [Category.{u} C]
    [Group G] [Finite G] [CategoricalGroupAction G C] [Abelian C]
    [Linear k C] [LocallyFinite k C] [∀ g : G, (act C g).Linear k]
    {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]
    {f : X ⟶ Y.obj}

-- No section or multiplier is required as input to the tensor product test (3.2).
example [MonoidalCategory C] [MonoidalGroupAction G C]
    (hf : f ≠ 0) (A B : EquivariantObject G C) :
    let σ := ProjectiveRep.normalizedSection (groupExtension k G X)
    let h := ProjectiveRep.normalizedSection_one (groupExtension k G X)
    Module.finrank k (Y ⟶ A ⊗ B) = Module.finrank k
      (projectiveMultiplicity σ h Y ⟶ projectiveMultiplicity σ h (A ⊗ B)) :=
  projective_multiplicity _ _ (Y := Y) hf _

-- Recover an equivariant arrow realizing the prescribed projective intertwiner.
example (σ : (groupExtension k G X).Section) (one : σ 1 = 1)
    (hf : f ≠ 0) {Z : EquivariantObject G C}
    (q : projectiveMultiplicity σ one Y ⟶ projectiveMultiplicity σ one Z) :
    ∃ p : Y ⟶ Z, ∀ v : X ⟶ Y.obj, v ≫ p.hom = q.hom.hom v := by
  obtain ⟨p, rfl⟩ := (projectiveHomEquiv σ one (Y := Y) hf Z).surjective q
  exact ⟨p, fun _ => rfl⟩

#print axioms ProjectiveRep.normalizedSection
#print axioms ProjectiveRep.sectionFactor_cocycle
#print axioms ProjectiveRep.sectionFactor_unit
#print axioms ProjectiveRep.sectionFactor_change
#print axioms ProjectiveRep.sectionHomEquiv
#print axioms StabilizerLift.multiplicityHomEquiv
#print axioms StabilizerLift.multiplicityHomEquiv_apply
#print axioms StabilizerLift.finrank_multiplicityHom
#print axioms StabilizerLift.exists_mono_iff_intertwiner
#print axioms StabilizerLift.stabilizer_cocycle
#print axioms StabilizerLift.projectiveMultiplicity
#print axioms StabilizerLift.projectiveMultiplicity_apply
#print axioms StabilizerLift.projectiveHomEquiv
#print axioms StabilizerLift.projective_multiplicity
#print axioms StabilizerLift.exists_mono_iff_projective
