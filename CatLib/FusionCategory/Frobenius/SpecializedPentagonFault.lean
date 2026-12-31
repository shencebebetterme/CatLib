/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:15:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedImages

/-! # Retaining unsuccessful pentagon tests over number fields -/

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
open AlgebraicPoints Filter
variable {A B : Representation ℂ (Ordered r 5) V} [FiniteDimensional ℂ V]

theorem character_repeat {G : Type} [Group G] (ι : Type) [Fintype ι] (π : Representation ℂ G V)
    (g : G) : character (bundle fun _ : ι => π) g = ∑ _i : ι, character π g := by
  let t := LinearMap.single ℂ (fun _ : ι => V)
  let u (i : ι) : (ι → V) →ₗ[ℂ] V := (π g).comp (LinearMap.proj i)
  have e : (bundle fun _ : ι => π) g = ∑ i, (t i).comp (u i) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    exact (LinearMap.sum_single_apply _ ((bundle fun _ : ι => π) g v)).symm
  rw [character,e,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm']
  have eq : (u i).comp (t i) = π g := by
    apply LinearMap.ext
    intro x
    simp [u,t]
  rw [eq]; rfl

/-- The witness is allowed to contain finitely many copies of the same
five-point action. Their character is recorded to avoid imposing any
compatibility on bases used in specialization. -/
def NumberFault (A : Representation ℂ (Ordered r 5) V) : Prop :=
  NumberAction A ∧ ((¬ EdgeSemisimple A Five.chart) ∨
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (d : Sample r (ι → V)),
      NumberSample d ∧ (∀ g, character d.ρ g = ∑ _i : ι, character A g) ∧ ¬ d.InSpan)

theorem specialize_fault (u : Fault A) :
    ∀ᶠ s in atTop, NumberFault (AlgebraicPoints.action s A) := by
  have := ordered_fg r 5
  rcases u with e|⟨ι,m,i,d,z,v⟩
  · filter_upwards [number_action A,AlgebraicPoints.edge_ss A Five.chart] with s t j
    exact ⟨t,Or.inl fun k => e (j.mp k)⟩
  have w : Tracks (fun g => ∑ _i : ι, character A g)
      (fun s g => ∑ _i : ι, character (AlgebraicPoints.action s A) g) :=
    Tracks.sum _ fun _ _ => (action_tracks A).trace
  have y := (Problem.five d).trace.same w (fun g =>
    show character d.ρ g = _ from z.symm ▸ character_repeat ι A g)
  filter_upwards [number_action A,Problem.numbers d,Problem.in_span_iff d,y] with s t h a k
  exact ⟨t,Or.inr ⟨ι,m,i,_,h,k,fun j => v (a.mp j)⟩⟩

theorem keep_type (m : NumberAction A) (h : LocalType A B) :
    ∀ᶠ s in atTop, LocalType A (AlgebraicPoints.action s B) := by
  have := ordered_fg r 5
  let J := {a : Fin 6 × Fin 6 // a.1.val ≤ a.2.val}
  filter_upwards [m.fixed,action_ss B,preserve_span h.2.1,eventually_all.mpr fun a : J =>
    keep_conjugacy (h.2.2 a.val.1 a.val.2 a.property (by omega))] with s e q d t
  rw [e] at d
  refine ⟨q.mpr h.1,d,fun i j ij jn => ?_⟩
  have k := t ⟨(⟨i,by omega⟩,⟨j,by omega⟩),ij⟩
  rwa [e] at k

end Move

end Association

end CatLib.Frobenius.Growth
