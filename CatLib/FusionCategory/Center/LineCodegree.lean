/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:45:55 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferLines

/-! # The formal codegree and central evaluations of a specified transfer line -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing CharacterProjector
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 680000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {χ ψ : GrothendieckRing C →+* ℂ}

namespace InducedUnit.Line
open FusionCenter.Restriction
variable {p : PivotalStructure C} (hs : p.IsSpherical)
    {a b : SimpleClass (Center C)} (l : Line p a χ)

include hs l

theorem dimension_and_transfer :
    pivotalDimension ℂ p a.rep.1 =
      (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) / dualCodegree χ ∧
    HasTransferCharacter p a.rep χ := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨f,h⟩ := character_constituent_lines p hs (fun _ : Unit => χ) (by intro i j _; rfl)
  obtain ⟨dim,tr,m⟩ := h ()
  have w := line_of_transfer p _ ((vacuum_induction _).symm.trans m) χ tr
  rw [l.constituent hs w]
  exact ⟨dim,tr⟩

/-- Reciprocity using formal codegrees for any two multiplicity-one constituents. -/
theorem reciprocity (m : Line p b ψ) :
    χ (of b.rep.1) * dualCodegree ψ = ψ (of a.rep.1) * dualCodegree χ := by
  obtain ⟨da,f,nf,ef⟩ := l.dimension_and_transfer hs
  obtain ⟨db,g,ng,eg⟩ := m.dimension_and_transfer hs
  have h := transfer_evaluation_symmetry p a.rep b.rep nf ng (ef b.rep.1) (eg a.rep.1)
  have ca : dualCodegree χ ≠ 0 := fun z => (dualCodegree_positive χ).ne' (congrArg Complex.re z)
  have cb : dualCodegree ψ ≠ 0 := fun z => (dualCodegree_positive ψ).ne' (congrArg Complex.re z)
  have d := sphericalGlobalDimension_ne_zero p hs
  rw [da,db] at h
  field_simp [ca,cb,d] at h
  exact h.trans (mul_comm _ _)

end InducedUnit.Line
end CatLib
