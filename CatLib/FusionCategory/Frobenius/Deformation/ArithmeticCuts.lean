/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:29:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SeriesOrder

/-! # Arithmetic congruence representations for the three-point system

The order and its quotients may be infinite. One basis realizes the
geometric operators and the normalized transport at every depth.
Arithmetic extension preserves the prescribed ramification set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
open Rational
variable {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

abbrev Slots (ℓ : ℕ) [Fact ℓ.Prime] (V : Type) [AddCommGroup V] [Module (SeriesClosure ℓ) V] :=
  Fin (finrank (SeriesClosure ℓ) V)

structure ArithmeticCuts (A : ThreePointSystem ℓ p k V ρ) where
  basis : WeilMatrices (Slots ℓ V) (seriesOrder ℓ) ρ A.S
  rep : ∀ n, MRep (absolute k) (Slots ℓ V) (seriesCut ℓ n)
  locally : ∀ n x, ∀ᶠ y in 𝓝 x, rep n y = rep n x
  lift : ∀ n, rep n A.lift = (seriesReduce ℓ n).mapMatrix basis.turn
  restriction : ∀ n g, rep n (includeGeo k g) = (seriesReduce ℓ n).mapMatrix (basis.geo g)

theorem ThreePointSystem.cuts (A : ThreePointSystem ℓ p k V ρ) : Nonempty (ArithmeticCuts A) := by
  have := series_residue (k := ZMod ℓ)
  have : CompactSpace (absolute k) := geometric_compact
  have := disconnected k
  have u : Transports (includeGeo k) ρ A.lift A.unit.unit := by
    intro x y v
    apply A.acts
    rw [← A.lift_eq]
    exact RingEquiv.ext fun t => DFunLike.congr_fun v t
  obtain ⟨w,h⟩ := u.powers (geometric_normal k) (includeGeo_injective k)
  obtain ⟨D,_,_,L,t,c⟩ := A.model
  obtain ⟨B⟩ := c.weil t A.simple (T := A.unit.unit) A.normalized w h
    (seriesValuation ℓ) (series_dominates ℓ) (finBasis _ _)
  obtain ⟨d⟩ := degree k
  have l := (Rational.lifted A.coord A.base).choose_spec.2
  choose F f g x using B.finite_lift (closed_embedding k) d.kernel d.continuous
    (d.lift A.lift l) u
  exact ⟨B,F,f,g,x⟩

namespace ArithmeticCuts
variable {A : ThreePointSystem ℓ p k V ρ} (B : ArithmeticCuts A)

theorem unramified (n : ℕ) : Unramified k (B.rep n) := by
  intro g hg
  rw [B.restriction,B.basis.trivial (T := A.unit.unit) (A.outside _ hg), map_one]

theorem finite (n : ℕ) : (range (B.rep n)).Finite := by
  let _ : TopologicalSpace (Matrix (Slots ℓ V) (Slots ℓ V) (seriesCut ℓ n)) := ⊥
  have : DiscreteTopology (Matrix (Slots ℓ V) (Slots ℓ V) (seriesCut ℓ n)) := ⟨rfl⟩
  have : CompactSpace (absolute k) := geometric_compact
  have c : Continuous (B.rep n) := continuous_iff_continuousAt.mpr fun x =>
    tendsto_const_nhds.congr' ((B.locally n x).mono fun _ t => t.symm)
  exact (isCompact_range c).finite_of_discrete

theorem weil (n : ℕ) (g : Rational.geometric k) (m : ℕ) :
    B.rep n (includeGeo k g * A.lift ^ m) =
      (seriesReduce ℓ n).mapMatrix (B.basis.geo g * B.basis.turn ^ m) := by
  rw [map_mul,map_pow,B.restriction,B.lift,map_mul,map_pow]

end ArithmeticCuts

end CatLib.Frobenius.Deformation
