/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:11:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompanionWeights
public import CatLib.FusionCategory.Frobenius.ConfigurationTwists
public import CatLib.FusionCategory.Frobenius.LocalTraceBounds

/-! # A finite-field input for the periodic integrality step in §4

This isolates the finite-field geometry in the argument of
Esnault–Groechenig, §3. Finite generation, finiteness of rigid characters,
the count of geometric companions, extraction of the two highest weights,
and the local bounds on traces are theorems here. Specialization, existence
of companions, and the trace formula with Betti multiplicities are inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module NumberField IsDedekindDomain

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {S : Set G} {r : ℕ}

/-- The family is indexed by the group, the underlying vector space, and
a common power relation on the peripheral elements. -/
structure Admissible (S : Set G) (r : ℕ) (σ : Representation ℂ G V) : Prop where
  irr : σ.IsIrreducible
  det : determinantFinite σ
  power : ∀ g ∈ S, σ (g^r) = 1
  rig : Parabolic S (Rep.of (σ.linHom σ))

variable (V) in
def family (S : Set G) (r : ℕ) : Set (G → ℂ) :=
  {χ | ∃ σ : Representation ℂ G V, Admissible S r σ ∧ character σ = χ}

variable (V) in
theorem family_finite [Group.FG G] (S : Set G) (hr : 0 < r) : (family V S r).Finite := by
  apply (rigidCharacters_finite V S (fun _ => r)).subset
  rintro χ ⟨σ,hσ,e⟩
  exact ⟨σ,hσ.rig,fun g hg => ⟨hr,hσ.power g hg⟩,e⟩

variable {A : Type} [Group A] [TopologicalSpace A]
  {K : Type} [Field K] [TopologicalSpace K] [T2Space K]
  {L : Type} [NormedField L] {κ : ℂ →+* K} {ι : ℂ →+* L}
  {s : G →* A} {X : PointTests A}

/-- Arithmetic extensions and agreeing Frobenius traces at two places.
The comparison on the geometric group is made only at the source. -/
structure Transfer (s : G →* A) (X : PointTests A) (κ : ℂ →+* K) (ι : ℂ →+* L)
    (S : Set G) (σ : Representation ℂ G V) (ρ τ : Representation ℂ A V) : Prop where
  extends_source : pull ρ s = σ
  source : ContinuousAtPlace κ ρ
  target : ContinuousAtPlace ι τ
  det : determinantFinite τ
  ss : (pull τ s).IsSemisimpleRepresentation
  agree : ∀ a ∈ X.tests, character ρ a = character τ a
  weights_source : X.TraceFormula s S ρ
  weights_target : X.TraceFormula s S τ

omit [T2Space K] in
theorem Transfer.matches [Group.FG G] {σ : Representation ℂ G V}
    {ρ τ : Representation ℂ A V} (h : Transfer s X κ ι S σ ρ τ)
    (hs : ∀ g ∈ S, s (g^r) = 1) (adm : Admissible S r σ) :
    Matches s X.tests κ ι (family V S r) ρ τ (character σ) := by
  have ha : Admissible S r (pull ρ s) := h.extends_source.symm ▸ adm
  obtain ⟨irr,rig⟩ := PointTests.transport h.weights_source h.weights_target h.agree
    ha.irr ha.rig h.ss
  refine ⟨congrArg character h.extends_source,h.source,h.target,h.det,irr,
    ⟨pull τ s,⟨irr,?_,?_,rig⟩,rfl⟩,h.agree⟩
  · exact h.det.subset fun _ ⟨g,hg⟩ => ⟨s g,hg⟩
  intro g hg
  change τ (s (g^r)) = 1
  rw [hs g hg,map_one]

variable (V) in
/-- A simultaneous specialization through the local power quotient and
a companion comparison at a chosen coefficient embedding. -/
def Specialization (S : Set G) (r : ℕ) (ι : ℂ →+* L) : Prop :=
  ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : CompactSpace A)
    (s : G →* A) (X : PointTests A)
    (K : Type) (_ : Field K) (_ : TopologicalSpace K) (_ : T2Space K) (κ : ℂ →+* K),
    NormalImage s ∧ (∀ g ∈ S, s (g^r) = 1) ∧
    ∀ σ : Representation ℂ G V, Admissible S r σ →
      ∃ ρ τ : Representation ℂ A V, Transfer s X κ ι S σ ρ τ

theorem bound_of_specialization [Group.FG G] {σ : Representation ℂ G V}
    (hr : 0 < r) (adm : Admissible S r σ) (sp : Specialization V S r ι) :
    ∃ C : ℝ, ∀ g, ‖ι (character σ g)‖ ≤ C := by
  obtain ⟨A,_,_,_,s,X,K,_,_,_,κ,normal,pow,matchings⟩ := sp
  refine bounded (V := V) (κ := κ) normal X.dense (family_finite V S hr) ?_ ⟨σ,adm,rfl⟩
  rintro χ ⟨π,hπ,rfl⟩
  obtain ⟨ρ,τ,h⟩ := matchings π hπ
  exact ⟨ρ,τ,h.matches pow hπ⟩

attribute [local instance] TraceField.nf

/-- The source prime and the reduction point may depend on the target place. -/
def AtPrime (S : Set G) (r : ℕ) {σ : Representation ℂ G V}
    (F : TraceField σ) (v : HeightOneSpectrum (𝓞 F.K)) : Prop :=
  ∃ (L : Type) (_ : NormedField L) (ι : ℂ →+* L), Above F v ι ∧ Specialization V S r ι

theorem local_bound [Group.FG G] {σ : Representation ℂ G V}
    (hr : 0 < r) (adm : Admissible S r σ) (F : TraceField σ)
    {v : HeightOneSpectrum (𝓞 F.K)} (h : AtPrime S r F v) (g : G) :
    F.BoundedAt g v := by
  obtain ⟨L,_,ι,hv,sp⟩ := h
  exact boundedAt_of_norm F hv (bound_of_specialization hr adm sp) g

end CatLib.Frobenius.External.Companion

namespace CatLib.Frobenius.Sphere
open External External.Companion ColoredBraid Module

/-- Only ask for specialization at the exceptional primes of the trace
field, and only in cases that survive the elementary reductions. -/
def PeriodicCompanions : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ w : Fin n → I,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 4 ≤ finrank ℂ V → Profile.TraceCase ρ →
    ∀ r : ℕ, 0 < r → Admissible (twists (stabilizer w)) r ρ →
    (testWords ρ).Nonempty →
    ∀ F : TraceField ρ, ∀ v ∈ F.primes, AtPrime (twists (stabilizer w)) r F v

theorem periodicLocalBounds_of_companions (h : PeriodicCompanions) : PeriodicLocalBounds := by
  intro I n hn w V _ _ _ ρ d test irr det p rig
  have := stabilizer_fg w
  obtain ⟨r,hr,pow⟩ := uniform_twist_period w ρ p
  have adm : Admissible (twists (stabilizer w)) r ρ := ⟨irr,det,pow,rig⟩
  intro F l hl v hv
  exact local_bound hr adm F (h hn w ρ d test r hr adm ⟨l,hl⟩ F v hv) l.prod

theorem configuration_of_companions (h : PeriodicCompanions) : ConfigurationIntegrality :=
  configuration_iff_local.mpr (periodicLocalBounds_of_companions h)

end CatLib.Frobenius.Sphere
