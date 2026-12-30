/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:28:54 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingCoordinates
public import CatLib.FusionCategory.FusionMultiplicity.RibbonSymbols
public import CatLib.FusionCategory.FusionMultiplicity.VacuumContraction
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCrossing

/-! # Polynomial constraints for double braiding and dimension

The equations record every entry of the double braiding and one vacuum
closure per label. The latter forces rigidity, even if the prescribed
dimensions were arbitrary scalars. The inverse crossing proves that each
vacuum entry is a unit. The pentagon identifies the two snake coefficients.
Hence both conditions are enforced without adding inverse variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
open MvPolynomial
variable {U : Type z}

/-- A specified dimension is necessarily a unit, independently of balancing. -/
theorem RigidForm.HasDimensions.isUnit {P : N.RigidForm k} {B : BraidingSymbols P.data}
    {θ : I → kˣ} {d : I → k} (h : P.HasDimensions B θ d) (a : I) : IsUnit (d a) :=
  (B.vacuum_units (P.cupSlot a) (P.capSlot a) (P.capSlot_eq a) (θ := θ a) (h a)).1

variable (N)

/-- A matrix coefficient of the balancing equation with denominators cleared. -/
def monodromyPolynomial (θ : I → kˣ) (a b c : I) (i j : N.Slot a b c) :
    MvPolynomial (N.SymbolCoordinate U) k :=
  C ((θ a : k) * (θ b : k)) *
      (∑ t : N.Slot b a c, X (N.rCoord a b c i t) * X (N.rCoord b a c t j)) -
    C ((θ c : k) * (1 : Matrix (N.Slot a b c) (N.Slot a b c) k) i j)

/-- All matrix entries, with no restriction on channel multiplicities. -/
def monodromyEquations (θ : I → kˣ) : Set (MvPolynomial (N.SymbolCoordinate U) k) :=
  {p | ∃ a b c i j, p = N.monodromyPolynomial θ a b c i j}

variable (A : N.Recoupling k) (B : BraidingSymbols A) (x : U → k)

theorem aeval_monodromyPolynomial (θ : I → kˣ) (a b c : I) (i j : N.Slot a b c) :
    aeval (N.symbolPoint A B x) (N.monodromyPolynomial θ a b c i j) =
      (((θ a : k) * (θ b : k)) • (B.R a b c * B.R b a c)) i j -
        ((θ c : k) • (1 : Matrix (N.Slot a b c) (N.Slot a b c) k)) i j := by
  simp only [monodromyPolynomial, map_sub, map_mul, map_sum, aeval_C, aeval_X, Algebra.algebraMap_self_apply,
    symbolPoint_rCoord, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

theorem monodromyEquations_iff (θ : I → kˣ) :
    (∀ p ∈ N.monodromyEquations θ, aeval (N.symbolPoint A B x) p = 0) ↔ B.HasMonodromy θ := by
  constructor
  · intro h a b c
    refine Matrix.ext fun i j => ?_
    have t := h _ ⟨a,b,c,i,j,rfl⟩
    rwa [aeval_monodromyPolynomial, sub_eq_zero] at t
  · rintro h _ ⟨a,b,c,i,j,rfl⟩
    rw [aeval_monodromyPolynomial, h a b c, sub_self]

variable (dual : I → I) (inv : Function.Involutive dual)
  (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))
  (θ : I → kˣ) (d : I → k)

/-- Closing a single crossing gives a linear constraint on the vacuum entries. -/
def dimensionPolynomial (a : I) : MvPolynomial (N.SymbolCoordinate U) k :=
  C (θ a : k) * X (N.rCoord a (dual a) N.unit
    (N.cupSlot dual inv vac a) (N.capSlot dual vac a)) -
    C (d a) * X (N.fCoord a (dual a) a a N.vacuum N.vacuum)

theorem aeval_dimensionPolynomial (a : I) :
    aeval (N.symbolPoint A B x) (N.dimensionPolynomial dual inv vac θ d a) =
      (θ a : k) * B.R a (dual a) N.unit (N.cupSlot dual inv vac a) (N.capSlot dual vac a) -
        d a * A.F a (dual a) a a N.vacuum N.vacuum := by
  simp only [dimensionPolynomial, map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply, symbolPoint_rCoord,
    symbolPoint_fCoord]

/-- The two families of equations supplement the recoupling and braiding ideal. -/
def modularEquations : Set (MvPolynomial (N.SymbolCoordinate U) k) :=
  N.monodromyEquations θ ∪ Set.range (N.dimensionPolynomial dual inv vac θ d)

theorem modularEquations_iff :
    (∀ p ∈ N.modularEquations dual inv vac θ d, aeval (N.symbolPoint A B x) p = 0) ↔
      B.HasMonodromy θ ∧ ∀ a, (θ a : k) *
        B.R a (dual a) N.unit (N.cupSlot dual inv vac a) (N.capSlot dual vac a) =
        d a * A.F a (dual a) a a N.vacuum N.vacuum := by
  rw [← N.monodromyEquations_iff A B x θ]
  constructor
  · intro h
    refine ⟨fun p hp => h p (.inl hp), fun a => ?_⟩
    have t := h _ (.inr ⟨a, rfl⟩)
    rwa [aeval_dimensionPolynomial, sub_eq_zero] at t
  · rintro ⟨h, t⟩ p (hp | ⟨a, rfl⟩)
    · exact h p hp
    · rw [aeval_dimensionPolynomial, t a, sub_self]

/-- Additional coordinate conditions survive rigidification because neither
the recoupling nor the crossing changes. The auxiliary coordinate type can
be empty. -/
theorem modular_points_iff (Q : Set (MvPolynomial (N.SymbolCoordinate U) k)) :
    (∃ (A : N.Recoupling k) (B : BraidingSymbols A) (x : U → k),
      ∀ p ∈ N.modularEquations dual inv vac θ d ∪ Q, aeval (N.symbolPoint A B x) p = 0) ↔
    ∃ P : N.RigidForm k, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
      B.HasMonodromy θ ∧ P.HasDimensions B θ d ∧
        ∃ x : U → k, ∀ p ∈ Q, aeval (N.symbolPoint P.data B x) p = 0 := by
  constructor
  · rintro ⟨A, B, x, hx⟩
    obtain ⟨m, h⟩ := (N.modularEquations_iff A B x dual inv vac θ d).mp
      (fun p hp => hx p (.inl hp))
    have hu (a : I) : IsUnit (A.F a (dual a) a a N.vacuum N.vacuum) :=
      (B.vacuum_units _ _ (N.capSlot_eq dual vac a) (θ := θ a) (h a)).2
    exact ⟨A.rigidFormOfUnit dual inv vac hu, rfl, B, m, h, x, fun p hp => hx p (.inr hp)⟩
  · rintro ⟨P, rfl, B, m, h, x, hx⟩
    refine ⟨P.data, B, x, ?_⟩
    rintro p (hp | hp)
    · exact (N.modularEquations_iff P.data B x P.dual inv vac θ d).mpr ⟨m, h⟩ p hp
    · exact hx p hp

end CatLib.FusionMultiplicity.Rules
