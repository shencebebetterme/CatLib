/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:27:24 +08:00
-/
module

public import CatLib.Models.WZW.Fields.SimpleGraph
public import CatLib.Models.WZW.Fields.TypeE8Two
public import CatLib.Models.WZW.Fields.TypeE8Three
public import CatLib.Models.WZW.Fields.TypeE8Four
public import CatLib.Models.WZW.Fields.TypeE8Branch

/-! # Individual dimension fields in type E₈ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "O" => Weight.vacuum E₈ k
local notation "L" => Weight E₈ k

theorem simple_graph (h : k ≠ 2) : SimpleGraph E₈ k := by
  intro S s a m p
  by_cases low : k < 2
  · exact (p (eq_vacuum_of_lt_two low a)).elim
  have le : 2 ≤ k := by omega
  apply (generating le).all s
  rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl|rfl|e
  · exact Level3.force s a m p
  · exact Level4.force s a m p
  exact high le s a m p e

theorem labels [Fintype (SimpleClass (W .E₈ k))] (p : 1 ≤ k) (a : L) :
    a.labelField = ⊥ ∨ a.labelField = (fusionBasedRingData (C := W E₈ k) ℂ).simpleFPField := by
  by_cases e : k = 2
  · subst k
    exact a.labelField_of_rational p level_two.1
  exact SimpleGraph.labels (simple_graph e) a

end CatLib.WZW.TypeE8
