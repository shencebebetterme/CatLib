/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:26:45 +08:00
-/
module

public import CatLib.Models.WZW.Fields.DimensionSupport
public import CatLib.Models.WZW.Fields.FusionGraph

/-! # Dimension fields in the absence of proper nontrivial fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open SlTwo (realField)
variable {t : DynkinType} {k : ℕ}
local notation "O" => Weight.vacuum t k
local notation "D" => t.charge k
local notation "N" => t.verlinde k

def SimpleGraph (t : DynkinType) (k : ℕ) : Prop :=
  ∀ {S : Weight t k → Prop}, FusionClosed S → ∀ a, S a → a ≠ Weight.vacuum t k → ∀ b, S b

theorem Generating.all {v : Weight t k} (g : Generating v) {S : Weight t k → Prop}
    (s : FusionClosed S) (h : S v) : ∀ a, S a :=
  g _ s.vacuum fun _ _ m => s.mul m h

theorem SimpleGraph.adjoint (g : SimpleGraph t k) {S : Weight t k → Prop}
    (s : FusionClosed S) (a) (p : S a) (ne : a ≠ O) : ∀ b, Diagonal S b :=
  fun b => s.diagonal (g s a p ne b)

local notation "BData" => fusionBasedRingData (C := W t k) ℂ
variable [Fintype (SimpleClass (W t k))]

theorem SimpleGraph.field (g : SimpleGraph t k) (a : Weight t k) (p : a ≠ O) :
    a.labelField = (BData).simpleFPField :=
  le_antisymm a.labelField_le ((simple_le_iff _).mpr
    (g (dimension_closed a.labelField) a (mem_adjoin_simple_self ℚ _) p))

theorem SimpleGraph.labels (g : SimpleGraph t k) (a : Weight t k) :
    a.labelField = ⊥ ∨ a.labelField = (BData).simpleFPField := by
  by_cases h : a = O
  · left
    exact bot_unique (adjoin_simple_le_iff.mpr (by simp [h]))
  exact Or.inr (g.field a h)

end CatLib.WZW
