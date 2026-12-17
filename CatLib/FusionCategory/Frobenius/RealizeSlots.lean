/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:10:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotGauge

/-! # Realizing each normalized vertex gauge by actual bases -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open FusionMultiplicity FusionMultiplicity.Rules FusionTree Module Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k]

def realize (u : N.VertexGauge k) : Bases N k := fun a b c =>
  if h : a ≠ N.unit ∧ b ≠ N.unit then
    change (slotBasis N k a b c) (transp (u ⟨(a,b,c),h⟩))⁻¹
  else slotBasis N k a b c

theorem normalized_realize (u : N.VertexGauge k) : Normalized (realize u) := by
  intro a b c h
  rw [realize,dite_eq_right (by tauto)]

theorem gauge_realize (u : N.VertexGauge k) : gauge (realize u) = u := by
  funext t
  obtain ⟨⟨a,b,c⟩,h⟩ := t
  change transp (transition (slotBasis N k a b c) (realize u a b c)) = _
  rw [realize,dite_eq_left h]
  let v := transp (u ⟨(a,b,c),h⟩)
  have he : transition (slotBasis N k a b c) (change (slotBasis N k a b c) v⁻¹) = v :=
    (congrArg Inv.inv (transition_change (slotBasis N k a b c) v⁻¹)).trans (inv_inv v)
  rw [he]
  exact Units.ext rfl

end CatLib.Frobenius.BraidCoordinates
