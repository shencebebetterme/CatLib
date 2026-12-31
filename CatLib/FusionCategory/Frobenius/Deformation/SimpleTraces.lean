/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:54:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SimpleFactors

/-! # The arithmetic trace test on the three-punctured line

Separate the positive-characteristic arithmetic assertion from all of
the topological and deformation arguments that use it.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]

abbrev Series (ℓ : ℕ) := PowerSeries (ZMod ℓ)
abbrev SeriesClosure (ℓ : ℕ) [Fact ℓ.Prime] := AlgebraicClosure (FractionRing (Series ℓ))

def seriesMap (ℓ : ℕ) [Fact ℓ.Prime] : Series ℓ →+* SeriesClosure ℓ :=
  (algebraMap (FractionRing (Series ℓ)) _).comp (algebraMap _ (FractionRing (Series ℓ)))

theorem seriesMap_injective : Injective (seriesMap ℓ) :=
  (algebraMap (FractionRing (Series ℓ)) (SeriesClosure ℓ)).injective.comp
    (IsFractionRing.injective _ _)

/-- An absolutely simple geometric system with finite determinant, together
with an arithmetic comparison. The cover and the integral model witness
tameness and continuity without asking for a splitting over the base ring. -/
structure ThreePointSystem (ℓ p : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [Finite k]
    (V : Type) [AddCommGroup V] [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V) where
  rank : 3 ≤ finrank (SeriesClosure ℓ) V
  simple : ρ.IsIrreducible
  det : (range (LinearMap.det.comp ρ)).Finite
  model : ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (L : MRep (Rational.geometric k) D (Series ℓ)), Adic L ∧ Coefficients (scalar (seriesMap ℓ) L) ρ
  outside : ∀ g ∈ Line.outside (Rational.const k) (Rational.coord k), ρ g = 1
  tame : ∃ (P : ProfiniteGrp.{0}) (η : Rational.geometric k →* P)
    (τ : Representation (SeriesClosure ℓ) P V) (j : Binary.Words →* P),
    Away p P ∧ Continuous η ∧ Surjective η ∧ DenseRange j ∧ Binary.peripheral (τ.comp j) ∧
      ρ = τ.comp η
  β : RingAut (Rational.Ω k)
  coord : β (Rational.coord k) = Rational.coord k
  base : ∀ d : Rational.const k, β (algebraMap (Rational.const k) (Rational.Ω k) d) =
    algebraMap (Rational.const k) (Rational.Ω k) (d ^ Nat.card k)
  S : End (SeriesClosure ℓ) V
  unit : IsUnit S
  normalized : LinearMap.det S = 1
  acts : ∀ g h : Rational.geometric k, h.toRingEquiv = β * g.toRingEquiv * β⁻¹ →
    S * ρ g = ρ h * S

/-- Only algebraicity of the geometric traces is required. -/
def SimpleTrace (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (V : Type) [AddCommGroup V]
    [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V),
    ThreePointSystem ℓ p k V ρ → ∀ g, IsIntegral (ZMod ℓ) (LinearMap.trace (SeriesClosure ℓ) V (ρ g))

/-- Specialization for one endomorphism, stripped of its extra choices
of paths and parameters. -/
structure LineAction (p : ℕ) (P : ProfiniteGrp.{0}) (F : P →* P) where
  k : Type
  [field : Field k]
  [finite : Finite k]
  [char : CharP k p]
  η : Rational.geometric k →* P
  continuous : Continuous η
  onto : Surjective η
  outside : ∀ g ∈ Line.outside (Rational.const k) (Rational.coord k), η g = 1
  β : RingAut (Rational.Ω k)
  coord : β (Rational.coord k) = Rational.coord k
  base : ∀ d : Rational.const k, β (algebraMap (Rational.const k) (Rational.Ω k) d) =
    algebraMap (Rational.const k) (Rational.Ω k) (d ^ Nat.card k)
  acts : ∀ g h : Rational.geometric k, h.toRingEquiv = β * g.toRingEquiv * β⁻¹ →
    η h = F (η g)

attribute [instance] LineAction.field LineAction.finite LineAction.char

variable {P : ProfiniteGrp.{0}} {F : P →* P}

def LineAction.of_realization [CharP k p] {A N : Type} [Field A] [Field N] [Algebra A N]
    {x : N} {π : Γ A x →* P} {f : P}
    (r : Realization π (Rational.const k) (Rational.coord k) (Nat.card k) F f) :
    LineAction p P F :=
  { k := k
    η := r.η
    continuous := r.continuous
    onto := r.onto
    outside := r.outside
    β := r.β
    coord := r.coord
    base := r.base
    acts := r.acts }

end CatLib.Frobenius.Deformation
