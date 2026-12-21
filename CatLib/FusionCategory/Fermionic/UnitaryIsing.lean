/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:40:12 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryExtension
public import CatLib.FusionCategory.Fermionic.Phases
public import CatLib.Models.Ising.UnitaryModular

/-! # A unitary generator of the sixteen shifts -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

/-- The Hilbert realization retains the original Ising braiding. -/
def ising_comparison : LinearBraidedEquivalence ℂ Ising.HilbertCategory Ising.model.C where
  equiv := Ising.hilbertEquivalence
  braided := {
    toMonoidal := inferInstanceAs Ising.hilbertEquivalence.functor.Monoidal
    braided := fun X Y => by
      change 𝟙 _ ≫ (β_ (Ising.hilbertEquivalence.functor.obj X)
        (Ising.hilbertEquivalence.functor.obj Y)).hom = _ ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  additive := inferInstanceAs Ising.hilbertEquivalence.functor.Additive
  linear := inferInstanceAs (Ising.hilbertEquivalence.functor.Linear ℂ)

theorem unitary_generator :
    ∃ Y : Witt.Model ℂ, HasUnitary Y ∧ Y.HasFermion ∧
      fusionGlobalFPDim (C := Y.C) ℂ = 4 ∧ classOf Y = classOf Ising.model := by
  obtain ⟨Y,u,⟨e⟩⟩ := unitary_model (X := Ising.model) ising_comparison
  obtain ⟨f,hf⟩ := generator.fermion
  exact ⟨Y,u,⟨_,hf.map e.equiv.functor⟩,
    (fusionGlobalFPDim_equivalence ℂ e.equiv).symm.trans generator.dim,
    (Witt.of_equivalence (X := Ising.model) (Y := Y) e).symm⟩

end CatLib.Fermionic
