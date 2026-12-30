/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:11:38 +08:00
-/
import integrations.gln.PolynomialProjection
import CatLib.FusionCategory.Frobenius.FiberBounds
import CatLib.FusionCategory.Frobenius.SphereDetection

/-! # Comparison by relative cohomology of a polynomial projection

Both direct images are tested on the same principal open of the
base. In degree one a strict weight gap suffices. Only degree zero is
required to be pure or to admit invariant projections.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B
variable {k V W : Type} [Field k] [Finite k]
    {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def Unram (k : Type) [Field k] [Algebra k A] (a : A)
    (ρ : Representation ℂ Γ₀ V) : Prop :=
  ∀ g, At k a 0 g → ρ g = 1

def points (k : Type) [Field k] [Algebra k A] (a : A) : Set (Γ₀ × ℕ) :=
  {x | 0 < x.2 ∧ At k a x.2 x.1}

structure Compatible (k : Type) [Field k] [Algebra k A] (a : A)
    (ρ : Representation ℂ Γ₀ V) (τ : Representation ℂ Γ₀ W) : Prop where
  left : Unram k a ρ
  right : Unram k a τ
  matching : MatchingAt (points k a) ρ τ

structure PurePair (k : Type) [Field k] [Algebra k A] (a : A)
    (ρ : Representation ℂ Γ₀ V) (τ : Representation ℂ Γ₀ W) : Prop
    extends Compatible k a ρ τ where
  pure : PureOver (points k a) ρ
  pure' : PureOver (points k a) τ

/-- A strict gap at every closed point suffices. After restriction
to a curve we use the sharper mixed estimate at one good place. -/
def Small (k : Type) [Field k] [Algebra k A] (a : A)
    (ρ : Representation ℂ Γ₀ V) : Prop :=
  ∀ g n, (g,n) ∈ points k a → ∀ z ∈ (ρ g).charpoly.roots, ‖z‖ < 1

structure MixedPair (k : Type) [Field k] [Algebra k A] (a : A)
    (ρ : Representation ℂ Γ₀ V) (τ : Representation ℂ Γ₀ W) : Prop
    extends Compatible k a ρ τ where
  bound : Small k a ρ
  bound' : Small k a τ

def Invariants (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (FractionFieldGaloisGroup A) V}
    {τ : Representation ℂ (FractionFieldGaloisGroup A) W},
    PlaceContinuous κ.toRingHom ρ → PlaceContinuous ι.toRingHom τ →
    ∀ {a : A}, a ≠ 0 → MixedPair k a ρ τ → ∀ g, Deg k g 1 →
      ((Geometric.inclusion A).invariantRoots ρ g).filter
        (fun z => middleRadius (Nat.card k) ≤ ‖z‖) =
      ((Geometric.inclusion A).invariantRoots τ g).filter
        (fun z => middleRadius (Nat.card k) ≤ ‖z‖)

variable [Algebra k A] [Algebra k B]

def DirectImages (k : Type) [Field k] [Algebra k A] [Algebra k B]
    (P : Projection A B) (b : B) (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  ∀ (S : (P.group b).Sequence (G0 A))
    {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (P.group b).Total V} {τ : Representation ℂ (P.group b).Total W}
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ),
    PurePair k b (pull ρ (P.group b).π) (pull τ (P.group b).π) →
      ∃ (_ : FiniteDimensional ℂ (adicCocycles κ.toRingHom (pull ρ
          (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A))))))
        (_ : FiniteDimensional ℂ (adicCocycles ι.toRingHom (pull τ
          (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A))))))
        (_ : FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ
          (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A))))))
        (_ : FiniteDimensional ℂ (adicH1 ι.toRingHom (pull τ
          (((P.group b).B (G0 A)).subtype.comp ((P.group b).i (G0 A))))))
        (a : A), a ≠ 0 ∧ PurePair k a (S.directZero ρ) (S.directZero τ) ∧
        MixedPair k a (S.directOne c) (S.directOne d)

variable {P : Projection A B} {b : B}
local notation "Q₀" => P.group b
local notation "π₀" => RelativeGroup.π (P.group b)
local notation "D₀" => G0 A
local notation "N₀" => Geometric.inclusion A
local notation "rad₀" => middleRadius (Nat.card k)

def Comparison (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (FractionFieldGaloisGroup A) V}
    {τ : Representation ℂ (FractionFieldGaloisGroup A) W}
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ),
    InvariantProjections ρ → InvariantProjections τ →
    ∀ {a : A}, a ≠ 0 → PurePair k a ρ τ → ∀ g, Deg k g 1 →
      (Geometric.inclusion A).Below c g (middleRadius (Nat.card k)) →
      (Geometric.inclusion A).Below d g (middleRadius (Nat.card k))

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 15000
omit [Finite k] in
theorem DirectImages.step (h : DirectImages k P b κ ι)
    (base : Comparison k A κ ι) (fixed : Invariants k A κ ι)
    (S : (Q₀).Sequence D₀)
    {ρ : Representation ℂ (Q₀).Total V} {τ : Representation ℂ (Q₀).Total W}
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (pr : InvariantProjections ρ) (ps : InvariantProjections τ)
    (pair : PurePair k b (pull ρ π₀) (pull τ π₀))
    (g : Γ) (dg : Deg k g 1) (st : S.Stable (π₀ g)) :
    S.total.Below c (π₀ g) rad₀ → S.total.Below d (π₀ g) rad₀ := by
  obtain ⟨m,n,m₁,n₁,a,na,u,v⟩ := h S c d pair
  have z := (P.degree k g 1).mpr dg
  exact S.bound_step (ρ := ρ) (τ := τ) (r := middleRadius (Nat.card k)) (a := π₀ g)
    (κ := κ.toRingHom) (ι := ι.toRingHom) c d pr ps st
    (base (S.continuous_zero c) (S.continuous_zero d) (S.arithmetic_projections pr)
      (S.arithmetic_projections ps) na u (P.q g) z)
    (fixed (S.continuous_one c) (S.continuous_one d) na v (P.q g) z)

end Relative
end CatLib.Frobenius.Gln
