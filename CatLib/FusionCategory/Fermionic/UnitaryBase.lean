/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:45:15 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryModels
public import CatLib.FusionCategory.Unitarity.Subcategory
public import CatLib.FusionCategory.SuperWitt.RelativeProduct

/-! # Recover the unitary structure on the unconfined sector -/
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

open SuperWitt in
/-- The entire centralizer in a unitary realization of an extension carries
the requisite unitary structure, even when the input sector is algebraic. -/
theorem Extends.unitary_base (h : Extends B X) (x : HasUnitary X) :
    ∃ (D : SuperWitt.Model ℂ) (_c : CStarCategory D.C) (_u : UnitaryMonoidalCategory D.C),
      Nonempty (LinearBraidedEquivalence ℂ B.C D.C) ∧ UnitaryExtends D X := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨c,u⟩ := x
  let := UnitaryFusionCategory.ofExisting X.C
  let := SimpleClass.fintype ℂ X.C
  let j := B.base.toLinearBraidedEmbedding.trans i
  let D := Complement.model j X.nd
  let S := Complement.sub j
  let w : LinearBraidedEmbedding ℂ D.C X.C :=
    { F := S.property.ι, ff := S.property.fullyFaithfulι }
  have test (V : X.C) : S.property V ↔ i.F.essImage V := by
    rw [Complement.mem,(B.base.minimal_iff i).mp hi]
    exact ⟨fun h W => (h W).symm,fun h W => (h W).symm⟩
  let t := S.unitaryFusionCategory
  let a := t.cstar
  let b := t.unitaryMonoidal
  let : CStarCategory D.C := a
  let : UnitaryMonoidalCategory D.C := b
  exact ⟨D,a,b,⟨i.equivToImage S.property test⟩,
    unitary_iff.mpr ⟨⟨w,(isMinimalExtension_iff w).mpr (Complement.fpDim j X.nd)⟩,⟨c,u⟩⟩⟩

end CatLib.Fermionic
