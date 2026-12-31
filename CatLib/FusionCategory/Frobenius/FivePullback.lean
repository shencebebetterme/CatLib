/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:11:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameDifferences

/-! # The five corner equations under a common substitution -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

namespace Move
variable {π : Representation ℂ (GroupOf r 4) V}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {P : End ℂ V}

variable {D₅ : Pencil.Chart Growth.first (GroupOf r 5)} {σ₅ : GroupOf r 5 →ₜ* GroupOf r 5}
    {R : Representation ℂ (GroupOf r 5) V} {A : Representation ℂ (Ordered r 5) V}
    [FiniteDimensional ℂ V]


theorem corners (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r 5 D₅ f σ₅)
    {m : Flag → GroupOf r 5} (h : FiveTurns σ₅ f m) (b : Basic κ μ V)
    (c : PlaceContinuous κ.toRingHom R) {B : cocycles₁ (Rep.of R)}
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (s : EdgeSemisimple (discrete R) Five.chart)
    {u : Flag → V} (k : Corners μ (discrete (R.comp σ₅.toMonoidHom))
      (restrict (pulled B σ₅) (External.Companion.incl _)) u) :
    Corners (push κ δ μ) (discrete R) (restrict B (External.Companion.incl _))
      (fun i => point B (m i) (u i)) := by
  intro e
  obtain ⟨x,y,w⟩ := k e
  refine ⟨move_fixed B (h e).start x,move_fixed B (h e).finish y,?_⟩
  let q := Weighted.side r e
  have z : (along R q).IsSemisimpleRepresentation := by
    have d : PlaceContinuous κ.toRingHom (along R q) := c.comp (extend q).continuous
    apply (discrete_ss d).mpr
    change (discrete (along R q)).IsSemisimpleRepresentation
    rw [discrete_along]
    exact s e.property
  have j : Frame σ₅ f q (m (Weighted.first e)) (m (last e)) := h.side e
  apply j.difference (u := u (Weighted.first e)) (v := u (last e)) hr a t.flip b c l z _ _ w
  · rw [show q (Four.zero r) = _ from (endpoints r e).1]
    exact x
  rw [show q (Four.one r) = _ from (endpoints r e).2]
  exact y

/-- Edge splitting and a single solution on all continuous four-point tests at κ. -/
def AtPlace (κ : ℂ ≃+* PadicAlgCl ℓ) (A : Representation ℂ (Ordered r 5) V) : Prop :=
  EdgeSemisimple A Five.chart ∧ ∃ μ : Hodge.Weighted.Weights (Ordered r 4), Basic κ μ V ∧
    ∀ b : cocycles₁ (Rep.of A), ∃ u, Corners μ A b u

theorem reflect (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r 5 D₅ f σ₅)
    (c : PlaceContinuous κ.toRingHom R) (h : AtPlace κ (discrete (R.comp σ₅.toMonoidHom))) :
    AtPlace κ (discrete R) := by
  have := ordered_fg r 5
  obtain ⟨e,μ,b,k⟩ := h
  have s : EdgeSemisimple (discrete R) Five.chart := (edges a t c).mp e
  refine ⟨s,push κ δ μ,b.push a,fun z => ?_⟩
  obtain ⟨B,l,w⟩ := extend_cocycle c z
  rw [show z = restrict B (External.Companion.incl _) from Subtype.ext (funext w).symm]
  obtain ⟨m,o⟩ := five_turns t
  obtain ⟨u,v⟩ := k (restrict (pulled B σ₅) (External.Companion.incl _))
  exact ⟨_,corners hr a t o b c l s v⟩

end Move

end Association

end CatLib.Frobenius.Growth
