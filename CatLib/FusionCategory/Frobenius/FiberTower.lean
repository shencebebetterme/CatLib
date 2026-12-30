/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:16:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberCongruence
public import CatLib.FusionCategory.Frobenius.RankinMoments
public import CatLib.FusionCategory.Frobenius.ProcyclicCompanion

/-! # Inducting over projections with curve fibers

A single number field for the forward traces suffices for the whole
tower. At the bottom one has a companion on the base. Each step only
asks for lifts on individual fibers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology

variable {V K : Type} [AddCommGroup V] [Module ℂ V] [NormedField K]

/-- Data needed along the successive projections, starting at a base
where a companion is already given. Each section takes the base tests
into the forward tests in the total space. -/
inductive FiberTower (ι : ℂ →+* K) :
    {A : ProfiniteGrp} → Set A → Representation ℂ A V → Prop where
  | start {A : ProfiniteGrp} {D : Set A} {ρ : Representation ℂ A V}
      (τ : Representation ℂ A V) (c : PlaceContinuous ι τ)
      (matchAt : ∀ x ∈ D, character τ x = character ρ x) : FiberTower ι D ρ
  | cover {A B : ProfiniteGrp} {D : Set A} {ρ : Representation ℂ A V}
      (f : B →* A) (o : IsOpenMap f)
      (tower : FiberTower ι (f ⁻¹' D) (pull ρ f)) : FiberTower ι D ρ
  | step {A B F : ProfiniteGrp} {Γ : Type} [Group Γ] [Group.FG Γ]
      {D : Set A} {T : Set B} {ρ : Representation ℂ A V}
      (s : Γ →* F) (d : DenseRange s)
      (π : A →* B) (c : Continuous π) (tests : MapsTo π D T)
      (σ : B →* A) (sectionTests : MapsTo σ T D)
      (coord : A → F) (at_one : Tendsto coord (𝓝 1) (𝓝 1))
      (lifts : FiberLifts ι D ρ (σ ∘ π) coord)
      (base : FiberTower ι T (pull ρ σ)) : FiberTower ι D ρ

variable [FiniteDimensional ℂ V] {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} {κ : ℂ ≃+* PadicAlgCl p}

/-- Start with the fundamental group of a finite field. -/
theorem FiberTower.of_procyclic {D : Set ProInt} {ρ : Representation ℂ ProInt V}
    (powers : ∀ x ∈ D, ∃ n : ℤ, frobenius ^ n = x)
    (u : UnitsAt ι.toRingHom ρ frobenius) :
    FiberTower (A := ProfiniteGrp.of ProInt) ι.toRingHom D ρ := by
  obtain ⟨τ,c,e⟩ := u.procyclic
  refine .start τ c ?_
  intro x hx
  obtain ⟨n,rfl⟩ := powers x hx
  exact e n

theorem FiberTower.near {A : ProfiniteGrp} {D : Set A} {ρ : Representation ℂ A V}
    (h : FiberTower ι.toRingHom D ρ) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (field : ∀ x ∈ D, character ρ x ∈ E) : NearIdentity ι.toRingHom D ρ := by
  induction h with
  | start τ c eq => exact NearIdentity.of_character c eq
  | cover f o _ ih =>
    exact NearIdentity.of_open f o (ih fun _ hx => field _ hx)
  | step s d π c tests σ t coord one lifts _ ih =>
    exact NearIdentity.of_trace_field d π c tests σ
      (ih fun x hx => field _ (t hx)) coord one lifts E field

variable {B : Type} [Group B] [TopologicalSpace B] [CompactSpace B] [IsTopologicalGroup B]
  [TotallyDisconnectedSpace B] {φ : B ≃ₜ* B} {A : ArithmeticAction φ}
  {X : FrobeniusPoints A.Total}

/-- A criterion for the arithmetic input without the congruence
hypothesis. The trace field concerns only the forward tests. -/
theorem FiberTests.of_towers
    (curves : EnoughCurves X.forward p ℓ)
    (towers : ∀ ρ : Representation ℂ A.Total V, PlaceContinuous κ.toRingHom ρ →
      ρ.IsIrreducible → determinantFinite ρ →
      FiberTower (A := ProfiniteGrp.of A.Total) ι.toRingHom X.forward ρ ∧
      ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ x ∈ X.forward, character ρ x ∈ E)
    (source : X.Weights V A.embed κ) (target : X.Weights V A.embed ι) :
    FiberTests V κ ι A X := by
  refine ⟨curves,fun ρ c ir det => ?_,source,target⟩
  obtain ⟨h,E,_,field⟩ := towers ρ c ir det
  exact h.near E field

/-- Deduce the common field and all the congruences from point lists
and estimates on curve L-functions. -/
theorem FiberTests.of_estimates {Γ : Type} [Group Γ] [Group.FG Γ] {s : Γ →* B}
    (d : DenseRange s) (curves : EnoughCurves X.forward p ℓ)
    (cover : X.Exhaustive)
    (tests : ∀ ρ : Representation ℂ A.Total V, PlaceContinuous κ.toRingHom ρ →
      ρ.IsIrreducible → determinantFinite ρ →
      FiberTower (A := ProfiniteGrp.of A.Total) ι.toRingHom X.forward ρ ∧
      X.RankinTests (character ρ))
    (source : X.Weights V A.embed κ) (target : X.Weights V A.embed ι) :
    FiberTests V κ ι A X := by
  refine of_towers curves (fun ρ c ir det => ?_) source target
  obtain ⟨tower,rankin⟩ := tests ρ c ir det
  exact ⟨tower,FrobeniusPoints.trace_field cover (curves.absolute d c ir det ι)
    rankin.determined⟩

end CatLib.Frobenius.External.Companion
