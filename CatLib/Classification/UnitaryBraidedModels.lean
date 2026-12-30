/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:00:55 +08:00
-/
module

public import CatLib.Classification.UnitaryModels
public import CatLib.FusionCategory.Grothendieck.UnitaryMarkedTransport

/-! # Braided, ribbon and modular unitary representatives

A braiding may be transported to a unitary tensor model in arbitrary
object and morphism universes. A prescribed ribbon structure can also
be retained exactly when its simple dimensions are positive.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedHilbert.UnitaryModel
open CategoryTheory FusionCenter TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
universe u v

theorem nonempty_iff_braided (C : Type*) [Category* C] [FusionCategory ℂ C] [BraidedCategory C] :
    Nonempty (UnitaryModel C) ↔ ∃ (D : Type u) (_ : CategoryTheory.Category.{v} D)
      (_ : UnitaryBraidedFusionCategory D), IsBraidedEquivalent ℂ D C := by
  rw [nonempty_iff_universes.{u,v}]
  constructor
  · rintro ⟨D,c,U,e⟩
    obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ℂ D C).mp e
    let B := BraidedCategory.ofFullyFaithful E.functor
    let H : UnitaryBraidedFusionCategory D :=
      { U with braided := B, braiding_unitary := Unitary.automatic_braiding }
    exact ⟨D,c,H,(isBraidedEquivalent_iff ℂ D C).mpr
      ⟨E,TensorGenerators.pullBraided E.functor,a,l⟩⟩
  · rintro ⟨D,c,U,e⟩
    exact ⟨D,c,U.toUnitaryFusionCategory,e.isTensorEquivalent⟩

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (r : RibbonStructure C)

theorem nonempty_iff_ribbon :
    Nonempty (UnitaryModel C) ∧ PositiveRibbon r ↔
      ∃ (D : Type u) (_ : CategoryTheory.Category.{v} D) (U : UnitaryRibbonFusionCategory D),
        RibbonStructure.EquivalentOver ℂ U.ribbon r := by
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨D,c,U,e⟩ := (nonempty_iff_braided.{u,v} C).mp h
    obtain ⟨E⟩ := (isBraidedEquivalent_iff_nonempty ℂ D C).mp e
    obtain ⟨s,q,_⟩ := Unitary.existsUnique_unitaryRibbon (C := D)
    let M : UnitaryRibbonFusionCategory D :=
      { toPremodularCategory := PremodularCategory.ofRibbon ℂ s
        cstar := U.cstar
        unitaryMonoidal := U.unitaryMonoidal
        unitaryRibbon := q }
    exact ⟨D,c,M,E,q.positive.map_app p E.equiv.functor E.equiv.fullyFaithfulFunctor⟩
  · rintro ⟨D,c,U,E,w⟩
    exact ⟨(nonempty_iff_braided.{u,v} C).mpr
      ⟨D,c,inferInstance,(isBraidedEquivalent_iff_nonempty ℂ D C).mpr ⟨E⟩⟩,
      (ModularDataEquiv.ofPreservesTwist ℂ U.ribbon r E w).positive U.unitaryRibbon.positive⟩

theorem nonempty_iff_modular :
    (Nonempty (UnitaryModel C) ∧ PositiveRibbon r) ∧ r.IsModular ℂ ↔
      ∃ (D : Type u) (_ : CategoryTheory.Category.{v} D) (U : UMTC D),
        RibbonStructure.EquivalentOver ℂ U.ribbon r := by
  rw [nonempty_iff_ribbon.{u,v}]
  constructor
  · rintro ⟨⟨D,c,U,E,w⟩,m⟩
    have d := (ModularDataEquiv.ofPreservesTwist ℂ U.ribbon r E w).toSMatrixEquiv.modular_iff.mpr m
    let M : UMTC D := { U with modular := d }
    exact ⟨D,c,M,E,w⟩
  · rintro ⟨D,c,U,E,w⟩
    exact ⟨⟨D,c,U.toUnitaryRibbonFusionCategory,E,w⟩,
      (ModularDataEquiv.ofPreservesTwist ℂ U.ribbon r E w).toSMatrixEquiv.modular_iff.mp U.modular⟩

end CatLib.GradedHilbert.UnitaryModel
