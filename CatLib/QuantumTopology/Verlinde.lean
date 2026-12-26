/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:45:16 +08:00
-/
module

public import CatLib.QuantumTopology.FusionRules
public import CatLib.QuantumTopology.RibbonMatrix
public import Canon.TensorCat.Verlinde.Proofs

/-! # The two categorical Verlinde identities (R565–566)

Transport the premodular product and the normalized modular formula across
the label equivalence. The output index of the latter is dualized before
the change of variables.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C) [Fintype (SimpleClass C)]

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r

theorem verlindeProduct (a i j : L) :
    S a i * S a j = d a * ∑ l : L, (fusionMultiplicity k i.rep j.rep l.rep : k) * S a l := by
  let := BraidedFusionCategory.ofExisting k C
  let := isFusion k C
  let := Fintype.ofEquiv _ (labels C)
  have h := (TensorCat.verlinde_formula_premodular_proved r.θ (premodular k r)).1
    (labels C a) (labels C i) (labels C j)
  rw [entry, entry, dimension, ← Equiv.sum_comp (labels C)] at h
  simpa only [fusionCoeff, entry] using h

theorem verlindeNormalized (hm : r.IsModular k) {δ : k} (hδ : δ ^ 2 = ∑ i : L, d i ^ 2)
    (i j m : L) :
    (fusionMultiplicity k i.rep j.rep m.rep : k) =
      ∑ a : L, S i a / δ * (S j a / δ) * (S (fusionDualClass k m) a / δ) /
        (S (fusionUnitClass k) a / δ) := by
  let := BraidedFusionCategory.ofExisting k C
  let := isFusion k C
  let := Fintype.ofEquiv _ (labels C)
  have h := (TensorCat.verlinde_formula_proved r.θ ((modularCriterion k r).mpr hm) δ
    (hδ.trans (premodularDim k r).symm)).2.2.2.2.2 (labels C i) (labels C j) (labels C m)
  rw [fusionCoeff, ← Equiv.sum_comp (labels C), ← labelUnit, ← labelDual] at h
  simpa only [entry] using h

end CatLib.QuantumTopology
