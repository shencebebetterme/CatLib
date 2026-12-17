/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:42:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveActive
public import CatLib.FusionCategory.Frobenius.SimpleChamber

/-! # The comparison on one pentagon and its occurrence in a larger chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Sphere Disk.Cuts Hodge Hodge.Polygon Boundary groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

namespace External

def FiveCompatible (S : FourForms V r) : Prop :=
  ∀ ρ : Representation ℂ (Ordered r 5) V, ρ.IsSemisimpleRepresentation →
    Compatible S ρ Five.chart

def FiveChamber (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    ∃ S : FourForms V r, FiveCompatible S

theorem OrderedFormsAt.five_chamber (forms : OrderedFormsAt r) : FiveChamber r := by
  intro W _ _ _
  obtain ⟨S,h⟩ := forms W
  exact ⟨S,fun ρ ss => h le_rfl ρ ss Five.chart⟩

theorem FiveChamber.joint (five : FiveChamber r) : JointRestriction (Five.curves r) := by
  intro B _ ss b hb
  obtain ⟨S,ch⟩ := five B
  obtain ⟨ω,hw⟩ := ch B.ρ ss
  obtain ⟨v,hv⟩ := detect_of_edges hw b
    ((trivialAlong_iff _ _).mpr (hb 0)) ((trivialAlong_iff _ _).mpr (hb 1))
    ((trivialAlong_iff _ _).mpr (hb 2))
  have le := Five.generate (TwistQuotient.fixesNegative b v) hv
  exact (H1π_eq_zero_iff b).mpr ⟨v,funext fun g => le (Subgroup.mem_top g)⟩

end External

namespace Hodge.Packets
open External Chord
variable (p : Packets n)

def active : Finset ℕ := Finset.univ.image p.cut

theorem active_ok : p.active ⊆ Finset.Icc 1 n := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_Icc.mpr ⟨p.positive.trans_le (p.ordered.monotone (Fin.zero_le i)),p.le i⟩

def positions : Fin 5 ≃o p.active :=
  let f : Fin 5 → p.active := fun i => ⟨p.cut i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let m : StrictMono f := fun _ _ h => p.ordered h
  have onto : Function.Surjective f := by
    rintro ⟨u,hu⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨i,rfl⟩
  { toEquiv := Equiv.ofBijective f ⟨m.injective,onto⟩
    map_rel_iff' := m.le_iff_le }

abbrev group (r : ℕ) := orderedMoving (n := n) r 1 p.active

def step (r : ℕ) (d : Diagonal) : p.group r :=
  Chord.edge n r (p.positions d.1) (p.positions d.2)

theorem step_val (r : ℕ) (d : Diagonal) (h : diagonal d) :
    (p.step r d).val = p.loopAt r d := by
  unfold step
  rw [edge_val _ _ (p.positions.strictMono (show d.1 < d.2 from
    Fin.lt_def.mpr (by have := h.1; omega))),reorder_one]
  rfl

theorem edge_mem (r : ℕ) {s x y : Diagonal} (e : Edge s x y) (g : Ordered r 4) :
    p.edge r e g ∈ p.group r := by
  have le : ⊤ ≤ (p.group r).comap (p.edge r e) := by
    rw [← Four.generate,Subgroup.closure_le]
    rintro _ (rfl|rfl|h)
    · change p.edge r e (Four.zero r) ∈ p.group r
      rw [(p.endpoints r e).1,← p.step_val r x e.start]
      exact (p.step r x).property
    · change p.edge r e (Four.one r) ∈ p.group r
      rw [(p.endpoints r e).2,← p.step_val r y e.finish]
      exact (p.step r y).property
    exact h.elim
  exact le (Subgroup.mem_top g)

def curve (r : ℕ) {s x y : Diagonal} (e : Edge s x y) : Ordered r 4 →* p.group r :=
  (p.edge r e).codRestrict _ (p.edge_mem r e)

theorem curve_ends (r : ℕ) {s x y : Diagonal} (e : Edge s x y) :
    p.curve r e (Four.zero r) = p.step r x ∧ p.curve r e (Four.one r) = p.step r y :=
  ⟨Subtype.ext ((p.endpoints r e).1.trans (p.step_val r x e.start).symm),
    Subtype.ext ((p.endpoints r e).2.trans (p.step_val r y e.finish).symm)⟩

end Hodge.Packets
end CatLib.Frobenius
