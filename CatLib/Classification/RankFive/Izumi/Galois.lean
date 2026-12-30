/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:49:28 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.GaloisTensor
public import CatLib.Classification.RankFive.Izumi.Reflection
public import CatLib.TensorCategory.Equivariantization.Galois
public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.Models.IzumiXu.Equivariantization
public import CatLib.Models.IzumiXu.Galois.Realization

/-! # Recovering the reflected Izumi–Xu category after scalar conjugation -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory CategoricalGroupAction CyclicTwo TensorCategory
open scoped IzumiXu.Reflection
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable (σ : ℂ ≃+* ℂ)
local notation "P" => (FusionTable.Realization.conjugate IzumiXu.Reflection.realization σ)

theorem conjugate_reduction :
    ∃ (D : Type 1) (_ : CategoryTheory.Category.{0} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D),
      IsTensorEquivalent ℂ D (IzumiXu.Galois.Space .six σ) ∧
      (∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) ∧
      IsTensorEquivalent ℂ (P).C (EquivariantObject Two D) := by
  have r := FusionMultiplicity.Rules.Recoupling.conjugate_equivalent σ (IzumiXu.recoupling .six)
  have s := (conjugate_categoryTable σ (IzumiXu.ordering.trans (IzumiXu.labels .six))).trans
    (IzumiXu.catalog .six)
  let t := TensorGroupAction.conjugate (C := IzumiXu.Category .six) (G := Two) σ
  have e := EquivariantObject.conjugate_equivalent (C := IzumiXu.Category .six) (G := Two) σ
  let S := FusionCategory.conjugate (C := IzumiXu.Category .six) σ
  refine ⟨IzumiXu.Category .six, inferInstance, S, IzumiXu.Reflection.action, t, r, ?_, e⟩
  exact acts_by_dual s IzumiXu.Reflection.rank

end CatLib.RankFive.Izumi
