/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:45:16 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.QuantumTopology.RibbonMatrix
public import CatLib.Modular.Verlinde.Diagonalization.Theorems

/-! # The Verlinde identities on the simple basis

The normalized formula dualizes the output index. Both identities use the
simple representatives of the fusion matrices.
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
  let := AdmitsFusion.ofExisting k C
  have h := (CatLib.TensorCategory.verlinde_formula_premodular_proved r.θ (premodular k r)).1
    a i j
  rw [entry, entry, dimension] at h
  simpa only [entry] using h

theorem verlindeNormalized (hm : r.IsModular k) {δ : k} (hδ : δ ^ 2 = ∑ i : L, d i ^ 2)
    (i j m : L) :
    (fusionMultiplicity k i.rep j.rep m.rep : k) =
      ∑ a : L, S i a / δ * (S j a / δ) * (S (fusionDualClass k m) a / δ) /
        (S (fusionUnitClass k) a / δ) := by
  let := BraidedFusionCategory.ofExisting k C
  let := AdmitsFusion.ofExisting k C
  have h := (CatLib.TensorCategory.verlinde_formula_proved r.θ ((modularCriterion k r).mpr hm) δ
    (hδ.trans (premodularDim k r).symm)).2.2.2.2.2 i j m
  rw [SimpleClass.dual_eq_fusionDualClass] at h
  simpa only [entry, fusionUnitClass, SimpleClass.unit] using h

end CatLib.QuantumTopology
