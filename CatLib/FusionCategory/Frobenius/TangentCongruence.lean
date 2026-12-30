/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:04:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberTower

/-! # Congruences using sections at punctures

The values at the extra points need only be limits of the good
traces at the target place. All stages use one totally bounded set
of traces. This removes the requirement that a section land in the
open test set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {A B F : ProfiniteGrp.{0}} {V K : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [NormedField K] {ι : ℂ →+* K} {S : Set K}
  {D : Set A} {T : Set B} {ρ : Representation ℂ A V} {x : A}

structure Controlled (ι : ℂ →+* K) (S : Set K) (ρ : Representation ℂ A V) (x : A) : Prop where
  unit : UnitsAt ι ρ x
  pure : PureAt ρ x
  trace : ι (character ρ x) ∈ S

namespace Controlled

theorem pullback {f : B →* A} {y : B} (h : Controlled ι S ρ (f y)) :
    Controlled ι S (pull ρ f) y := ⟨h.unit,h.pure,h.trace⟩

theorem of_lift {τ : Representation ℂ A V} (c : PlaceContinuous ι τ)
    (a : (ρ x).charpoly = (τ x).charpoly) (p : PureAt ρ x)
    (h : ι (character τ x) ∈ S) : Controlled ι S ρ x := by
  refine ⟨?_,p,by rwa [character_of_charpoly a]⟩
  unfold UnitsAt
  rw [a]
  exact c.unitsAt _

theorem exists_of_field {ℓ : ℕ} [Fact ℓ.Prime] (i : ℂ ≃+* PadicAlgCl ℓ)
    (u : ∀ x ∈ D, UnitsAt i.toRingHom ρ x) (p : ∀ x ∈ D, PureAt ρ x)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (h : ∀ x ∈ D, character ρ x ∈ E) :
    ∃ S : Set (PadicAlgCl ℓ), IsClosed S ∧ TotallyBounded S ∧
      ∀ x ∈ D, Controlled i.toRingHom S ρ x := by
  have c := precompact_of_trace_field i E h fun x hx => (u x hx).trace_le
  exact ⟨_,isClosed_closure,c.closure,fun x hx =>
    ⟨u x hx,p x hx,subset_closure ⟨x,hx,rfl⟩⟩⟩

end Controlled

variable [IsUltrametricDist K]

theorem FiberTower.near_of_bounded (h : FiberTower (A := A) ι D ρ)
    (b : TotallyBounded S) (a : ∀ x ∈ D, ι (character ρ x) ∈ S) :
    NearIdentity ι D ρ := by
  induction h with
  | start τ c e => exact NearIdentity.of_character c e
  | cover f o _ ih => exact NearIdentity.of_open f o (ih fun _ hx => a _ hx)
  | step s d π c tests σ t coord one lifts _ ih =>
    exact NearIdentity.of_fibers d π c tests σ (ih fun _ hx => a _ (t hx))
      coord one lifts (b.subset (Set.image_subset_iff.mpr a))

theorem NearIdentity.of_tangent {Γ : Type} [Group Γ] [Group.FG Γ] {s : Γ →* F}
    (d : DenseRange s) (π : A →* B) (c : Continuous π) (tests : MapsTo π D T)
    (σ : B →* A) (base : NearIdentity ι T (pull ρ σ))
    (coord : A → F) (at_one : Tendsto coord (𝓝 1) (𝓝 1))
    (b : TotallyBounded S)
    (fiber : ∀ x ∈ D, ∃ (P : ProfiniteGrp.{0}) (τ : Representation ℂ P V)
      (j : F →ₜ* P) (t : P), PlaceContinuous ι τ ∧ (∀ z, ι (character τ z) ∈ S) ∧
      character τ t = character ρ (σ (π x)) ∧ character τ (j (coord x)*t) = character ρ x) :
    NearIdentity ι D ρ := by
  apply of_eventually
  intro ε pos
  have cp : Tendsto π (𝓝 1) (𝓝 1) := by simpa using c.tendsto 1
  have ht := uniform_fiber_traces V d ι b pos
  filter_upwards [cp.eventually (base.eventually pos),at_one.eventually ht] with x hb hx hd
  obtain ⟨P,τ,j,t,cont,mem,bt,bx⟩ := fiber x hd
  have e := hx τ cont mem j t
  rw [bt,bx] at e
  refine (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le e ?_)
  have r := hb (tests hd)
  change dist (ι (character ρ (σ (π x)))) (ι (character ρ (σ 1))) ≤ ε at r
  rwa [map_one σ] at r

end CatLib.Frobenius.External.Companion
