/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:52:40 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ModelEquivalence
public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.FusionCategory.Unitarity.Embedding
public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence

/-! # Hilbert models of Deligne products -/

@[expose] public section
namespace CatLib.GradedHilbert.UnitaryModel
open CategoryTheory DeligneTensorProduct
universe v
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- An arbitrary pair of Hilbert presentations yields one for the
Deligne product, by tensoring the two comparison equivalences. -/
theorem deligneProduct {C D : Type*} [CategoryTheory.Category.{v} C] [CategoryTheory.Category.{v} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    (c : Nonempty (UnitaryModel C)) (d : Nonempty (UnitaryModel D)) :
    Nonempty (UnitaryModel (FusionProduct ℂ C D)) := by
  obtain ⟨U⟩ := c
  obtain ⟨V⟩ := d
  let := unitaryProduct U.Category V.Category
  exact of_tensor_equivalence (E := FusionProduct ℂ U.Category V.Category)
    (tensorCongr U.tensorEquivalent V.tensorEquivalent)

/-- Both factors inherit unitarizability along their canonical embeddings. -/
theorem deligneProduct_iff {C D : Type*} [CategoryTheory.Category.{v} C] [CategoryTheory.Category.{v} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] :
    Nonempty (UnitaryModel (FusionProduct ℂ C D)) ↔
      Nonempty (UnitaryModel C) ∧ Nonempty (UnitaryModel D) :=
  ⟨fun p => ⟨of_embedding (leftFactor ℂ C D) (leftFullyFaithful ℂ C D) p,
    of_embedding (rightFactor ℂ C D) (rightFullyFaithful ℂ C D) p⟩,
    fun h => deligneProduct h.1 h.2⟩

end CatLib.GradedHilbert.UnitaryModel
