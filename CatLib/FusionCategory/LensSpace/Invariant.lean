/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:30:23 +08:00
-/
module

public import CatLib.FusionCategory.LensSpace.Geometry
public import CatLib.Topology.LensSpace.Framing

/-! # The lens state sum on unmarked spaces -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace
open CategoryTheory MonoidalCategory FusionCenter Geometry

/-- Membership in the integral unknot surgery family, without a chosen marking. -/
def IsLens (Y : Type*) [TopologicalSpace Y] : Prop := ∃ n, Nonempty (Space n ≃ₜ Y)

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem IsLens.map (h : IsLens Y) (e : Y ≃ₜ Z) : IsLens Z := by
  obtain ⟨n,⟨i⟩⟩ := h
  exact ⟨n,⟨i.trans e⟩⟩

theorem IsLens.nonempty (h : IsLens Y) : Nonempty Y := by
  obtain ⟨n,⟨i⟩⟩ := h
  exact ⟨i (project n (rim 1,1))⟩

def IsLens.framing (h : IsLens Y) : ℕ := sSup (degrees h.nonempty.some)

theorem IsLens.framing_of (h : IsLens Y) {n : ℕ} (e : Space n ≃ₜ Y) :
    h.framing = n := framing_eq n e _

theorem IsLens.at_point (h : IsLens Y) (y : Y) : sSup (degrees y) = h.framing := by
  obtain ⟨n,⟨e⟩⟩ := h
  exact (framing_eq n e y).trans (framing_eq n e _).symm

theorem IsLens.framing_map (h : IsLens Y) (e : Y ≃ₜ Z) :
    (h.map e).framing = h.framing := by
  obtain ⟨n,⟨i⟩⟩ := h
  exact (framing_eq n (i.trans e) _).trans (framing_eq n i _).symm

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (p : PivotalStructure C)

/-- Evaluate the standard contraction at the intrinsic covering degree. -/
def invariant (h : IsLens Y) : ℂ := geometricSum p h.framing

theorem invariant_map (h : IsLens Y) (e : Y ≃ₜ Z) : invariant p (h.map e) = invariant p h := by
  rw [invariant,invariant,h.framing_map e]

theorem invariant_eq (h : IsLens Y) {n : ℕ} (e : Space n ≃ₜ Y) :
    invariant p h = stateSum p n := by
  rw [invariant,h.framing_of e,geometricSum_eq]

variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] (r : RibbonStructure (Center C))

theorem invariant_surgery (hs : p.IsSpherical) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (h : IsLens Y) (y : Y) :
    invariant p h = numerator r (sSup (degrees y)) / volume p ^ 2 := by
  rw [h.at_point y]
  exact geometric_surgery p r hs ht _

end CatLib.LensSpace
