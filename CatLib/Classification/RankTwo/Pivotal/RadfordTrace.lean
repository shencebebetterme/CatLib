/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Sphericalization.FourthDual

public import CatLib.Classification.RankTwo.Pivotal.RadfordCandidate

/-! # Balanced traces for the rank-two fourth-dual comparison -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

theorem rankTwoLift_trace_balanced (X : C) [Simple X] :
    leftQuantumTrace (rankTwoLift h X).1.hom =
      leftQuantumTrace (rightAdjointMate (rankTwoLift h X).1.inv) := by
  let e := (object_selfDual ℂ h X).some
  have eq : (rankTwoLift h X).1 = selfDualLift e := Iso.ext (rankTwoSelfDualExtension_simple h X e)
  rw [eq]
  exact (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm.injective (selfDualLift_dimension e)

/-- Balanced traces on products of the simple lifts give the monoidal
fourth duality, by semisimple nondegeneracy. -/
theorem rankTwoFourthDual_monoidal_of_balanced_tensor
    (ht : ∀ i j : SimpleClass C,
      let t := ((rankTwoLift h i.rep).1 ⊗ᵢ (rankTwoLift h j.rep).1) ≪≫ doubleDualTensor i.rep j.rep
      ∀ f : i.rep ⊗ j.rep ⟶ i.rep ⊗ j.rep,
        leftQuantumTrace (f ≫ t.hom) = leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate t.inv)) :
    FourthDualTensorCompatible (rankTwoFourthDual h) :=
  fourthSquare_tensorCompatible_of_balanced_tensor ℂ (rankTwoSelfDualExtension h)
    (fun i => rankTwoLift_trace_balanced h i.rep) ht

end CatLib.RankTwo
