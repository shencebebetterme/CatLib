/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:31:03 +08:00
-/
import CatLib.FusionCategory.Witt.CenterPositivity
import CatLib.FusionCategory.LocalModuleRibbon

/-! # Clients for positive ribbons, condensation and center dimensions -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}
    (h : PositiveRibbon r) (A : C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)

/-- A positive ribbon supplies the twist compatibility needed to condense
any connected étale algebra. -/
example :
    letI := LocalModules.braidedFusion ℂ A ha
    RibbonStructure (LocalModules A) :=
  LocalModules.ribbon ℂ A ha r (h.twist_eq_id ha)
end

section
variable (B : Type*) [Category* B] [FusionCategory ℂ B]

example :
    letI := FusionCategory.center ℂ B
    IsPseudoUnitary (Center B) → IsPseudoUnitary B :=
  (pseudoUnitary_center_iff B).mp

example [Fintype (SimpleClass (Center B))] :
    letI := FusionCategory.center ℂ B
    letI := BraidedFusionCategory.ofExisting ℂ (Center B)
    ∀ {r : RibbonStructure (Center B)}, PositiveRibbon r →
      r.θ.hom.app (canonicalAlgebra ℂ B).X = 𝟙 _ ∧ multiplicativeCentralCharge r = 1 := by
  let := FusionCategory.center ℂ B
  let := BraidedFusionCategory.ofExisting ℂ (Center B)
  intro r h
  exact ⟨h.twist_eq_id (canonicalAlgebra_lagrangian ℂ B).1, positive_center_charge B h⟩
end

#print axioms CatLib.FrobeniusPairing.eq_id_of_drinfeldTrace_ne_zero
#print axioms CatLib.IsConnectedEtaleAlgebraObject.twist_eq_id_of_dimension_ne_zero
#print axioms CatLib.FusionCenter.PositiveRibbon.twist_eq_id
#print axioms CatLib.FusionCenter.canonicalAlgebra_drinfeldDimension
#print axioms CatLib.FusionCenter.categoricalDim_of_positive_center
#print axioms CatLib.FusionCenter.pseudoUnitary_center_iff
#print axioms CatLib.FusionCenter.positive_center_charge
