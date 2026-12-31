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

variable {Q : Packets n} [FiniteDimensional ℂ V]

theorem packet_corners (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r n D f σ)
    {m : Flag → GroupOf r n} (h : Turns Q σ f m) (b : Basic κ μ V)
    (c : PlaceContinuous κ.toRingHom ρ) {B : cocycles₁ (Rep.of ρ)}
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (s : EdgeSemisimple (discrete ρ) Q)
    {u : Flag → V} (k : AtCorners Q μ (discrete (ρ.comp σ.toMonoidHom))
      (restrict (pulled B σ) (External.Companion.incl _)) u) :
    AtCorners Q (push κ δ μ) (discrete ρ) (restrict B (External.Companion.incl _))
      (fun i => point B (m i) (u i)) := by
  intro e
  obtain ⟨x,y,w⟩ := k e
  refine ⟨move_fixed B (h e).start x,move_fixed B (h e).finish y,?_⟩
  let q := onSide Q r e
  have z : (along ρ q).IsSemisimpleRepresentation := by
    have d : PlaceContinuous κ.toRingHom (along ρ q) := c.comp (extend q).continuous
    apply (discrete_ss d).mpr
    change (discrete (along ρ q)).IsSemisimpleRepresentation
    rw [discrete_along]
    exact s e.property
  have j : Frame σ f q (m (Weighted.first e)) (m (last e)) := h.side e
  apply j.difference (u := u (Weighted.first e)) (v := u (last e)) hr a t.flip b c l z _ _ w
  · rw [show q (Four.zero r) = _ from (Q.endpoints r e.property).1]
    exact x
  rw [show q (Four.one r) = _ from (Q.endpoints r e.property).2]
  exact y

/-- At a fixed place the weight is retained explicitly so that all
packet tests can be transported by the same substitution. -/
structure LocalSolution (κ : ℂ ≃+* PadicAlgCl ℓ)
    (μ : Hodge.Weighted.Weights (Ordered r 4)) (Q : Packets n)
    (τ : Representation ℂ (Ordered r n) V) : Prop where
  edge : EdgeSemisimple τ Q
  basic : Basic κ μ V
  solve : ∀ b : cocycles₁ (Rep.of τ), ∃ u, AtCorners Q μ τ b u

theorem LocalSolution.pull (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom ρ)
    (h : LocalSolution κ μ Q (discrete (ρ.comp σ.toMonoidHom))) :
    LocalSolution κ (push κ δ μ) Q (discrete ρ) := by
  have := ordered_fg r n
  have s : EdgeSemisimple (discrete ρ) Q := (packet_edges a t c Q).mp h.edge
  refine ⟨s,h.basic.push a,fun z => ?_⟩
  obtain ⟨B,l,w⟩ := extend_cocycle c z
  rw [show z = restrict B (External.Companion.incl _) from Subtype.ext (funext w).symm]
  obtain ⟨m,o⟩ := turns t Q
  obtain ⟨u,v⟩ := h.solve (restrict (pulled B σ) (External.Companion.incl _))
  exact ⟨_,packet_corners hr a t o h.basic c l s v⟩

theorem LocalSolution.iterate (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom ρ) {j : ℕ} (h : LocalSolution κ μ Q (translate σ ρ j)) :
    LocalSolution κ ((push κ δ)^[j] μ) Q (discrete ρ) := by
  induction j generalizing μ with
  | zero => exact h
  | succ j ih =>
    have e : Pencil.power σ.toMonoidHom (j+1) =
        (Pencil.power σ.toMonoidHom j).comp σ.toMonoidHom := by
      apply MonoidHom.ext
      intro x
      rw [Pencil.power_iterate,MonoidHom.comp_apply,Pencil.power_iterate,iterate_succ_apply]
    rw [translate,e] at h
    rw [iterate_succ_apply]
    exact ih (h.pull hr a t (Orbit.cont c σ j ⟨j,by omega⟩))

variable {D₅ : Pencil.Chart Growth.first (GroupOf r 5)} {σ₅ : GroupOf r 5 →ₜ* GroupOf r 5}
    {R : Representation ℂ (GroupOf r 5) V} {A : Representation ℂ (Ordered r 5) V}

theorem corners (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r 5 D₅ f σ₅)
    {m : Flag → GroupOf r 5} (h : FiveTurns σ₅ f m) (b : Basic κ μ V)
    (c : PlaceContinuous κ.toRingHom R) {B : cocycles₁ (Rep.of R)}
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (s : EdgeSemisimple (discrete R) Five.chart)
    {u : Flag → V} (k : Corners μ (discrete (R.comp σ₅.toMonoidHom))
      (restrict (pulled B σ₅) (External.Companion.incl _)) u) :
    Corners (push κ δ μ) (discrete R) (restrict B (External.Companion.incl _))
      (fun i => point B (m i) (u i)) :=
  packet_corners (Q := Five.chart) hr a t h b c l s k

/-- Edge splitting and a single solution on all continuous four-point tests at κ. -/
def AtPlace (κ : ℂ ≃+* PadicAlgCl ℓ) (A : Representation ℂ (Ordered r 5) V) : Prop :=
  EdgeSemisimple A Five.chart ∧ ∃ μ : Hodge.Weighted.Weights (Ordered r 4), Basic κ μ V ∧
    ∀ b : cocycles₁ (Rep.of A), ∃ u, Corners μ A b u

theorem reflect (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r 5 D₅ f σ₅)
    (c : PlaceContinuous κ.toRingHom R) (h : AtPlace κ (discrete (R.comp σ₅.toMonoidHom))) :
    AtPlace κ (discrete R) := by
  obtain ⟨e,μ,b,k⟩ := h
  have u : LocalSolution κ μ Five.chart (discrete (R.comp σ₅.toMonoidHom)) := ⟨e,b,k⟩
  have v := u.pull hr a t c
  exact ⟨v.edge,_,v.basic,v.solve⟩

end Move

end Association

end CatLib.Frobenius.Growth
