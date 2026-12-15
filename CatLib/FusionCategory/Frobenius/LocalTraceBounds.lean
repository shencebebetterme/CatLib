module

public import CatLib.FusionCategory.Frobenius.AlgebraicCharacter
public import CatLib.FusionCategory.Frobenius.RigidTriple
public import CatLib.FusionCategory.Frobenius.TraceDenominators
public import Mathlib.GroupTheory.Schreier

/-! # Local bounds at the finitely many possible denominator primes -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open ArtinBraid ColoredBraid Sphere Constituent Module
open scoped Classical

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem stabilizer_fg (w : Fin n → I) : Group.FG (stabilizer w) := by
  have : Group.FG (GroupOn n) := Group.fg_iff.mpr
    ⟨Set.range (generator n),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  have : (stabilizer w).FiniteIndex := Subgroup.finiteIndex_of_le (pure_le_stabilizer w)
  infer_instance

theorem configuration_trace_field (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    Nonempty (TraceField ρ) := by
  have := stabilizer_fg w
  exact traceField_nonempty ρ (algebraic_character ρ q rig)

/-- For each remaining word and prime, one multiplier clears the
denominators of the traces of every power of that word. -/
def LocalTraceBounds : Prop :=
  ∀ F : TraceField ρ, ∀ l : List (stabilizer w), 3 ≤ l.length → ConnectedSupport l →
    (∀ g ∈ l, g ∈ intervalGenerators w) → NeedsTrace ρ l →
      ∀ v ∈ F.primes, F.BoundedAt l.prod v

theorem integralModel_iff_local (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ ↔ LocalTraceBounds ρ := by
  refine ⟨fun h F l _ _ _ _ v _ => F.bounded_of_integral
    (fun _ => StableSpan.character h.stableSpan _) v,?_⟩
  intro h
  obtain ⟨F⟩ := configuration_trace_field ρ irr q rig
  rw [integralModel_iff_interval_traces ρ irr q,interval_traces_iff_reduced ρ q]
  exact fun l le c gen need => F.integral_of_bounded _ (h F l le c gen need)

/-- The quasi-unipotent version suffices for the original external input. -/
def QuasiLocalBounds : Prop :=
  ∀ {J : Type 1} {m : ℕ}, 4 ≤ m → ∀ u : Fin m → J,
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (stabilizer u) W), 3 ≤ finrank ℂ W → σ.IsIrreducible →
    (Set.range fun g => LinearMap.det (σ g)).Finite →
    (∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g) →
    Parabolic (twists (stabilizer u)) (Rep.of (σ.linHom σ)) → LocalTraceBounds σ

theorem esnaultGroechenig_of_local (h : QuasiLocalBounds) : EsnaultGroechenig := by
  apply esnaultGroechenig_iff_four.mpr
  intro J m hm u
  refine ⟨twistData u,cyclicTwists_peripheral u,?_⟩
  intro W _ _ _ σ d irr det localQuasi van
  have q : ∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g := by
    intro g hg
    obtain ⟨L,hL,a⟩ := (cyclicTwists_peripheral u).transverse g hg
    exact localQuasi L hL g a
  have rig := (parabolic_iff_traceZero σ).mpr ((twistData_iff u _).mp van)
  exact (integralModel_iff_local σ irr q rig).mpr (h hm u σ d irr det q rig)

end CatLib.Frobenius.External

namespace CatLib.Frobenius.Sphere
open External ColoredBraid Module

/-- For divisibility only the periodic case of the local bounds is needed. -/
def PeriodicLocalBounds : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ w : Fin n → I,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 3 ≤ finrank ℂ V → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → LocalTraceBounds ρ

theorem configuration_iff_local :
    ConfigurationIntegrality ↔ PeriodicLocalBounds := by
  constructor
  · intro h I n _ w V _ _ _ ρ _ irr det p rig
    exact (integralModel_iff_local ρ irr (fun g hg => (p g hg).quasiUnipotent) rig).mp
      (integralModel_of_stableSpan irr (h w ρ irr det p rig))
  intro h
  apply configuration_iff_beyond_triple.mpr
  intro I n hn w V _ _ _ ρ d irr det p rig
  have q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g :=
    fun g hg => (p g hg).quasiUnipotent
  exact (interval_traces_iff_reduced ρ q).mp ((integralModel_iff_interval_traces ρ irr q).mp
    ((integralModel_iff_local ρ irr q rig).mpr (h hn w ρ d irr det p rig)))

end CatLib.Frobenius.Sphere
