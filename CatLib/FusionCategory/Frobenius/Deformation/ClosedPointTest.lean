/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:10:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.WeilPowers

/-! # The closed-point form of the simple trace test

A projective trace permits the use of arithmetic Frobenius density
for systems defined by geometric monodromy and one lift. The orientation
of the trace is geometric, as in the usual Hecke eigenvalue formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
open Rational
variable {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (geometric k) V}
    {x : absolute k} {m : ℕ}

/-- A closed point specified by a valuation and a lift of its Frobenius.
The degree is over the given finite field. -/
def PointOver (v : ValuationSubring (K k)) (m : ℕ) (x : absolute k) : Prop :=
  v ≠ ⊤ ∧ 0 < m ∧ Nat.card (ResidueField v) = Nat.card k ^ m ∧
    ∃ w : ValuationSubring (Ω k), w.comap (algebraMap (K k) (Ω k)) = v ∧
      AtCusp w (Nat.card k ^ m) x.toRingEquiv

/-- Chebotarev with an arbitrary finite set of excluded places. -/
def PointDensity (k : Type) [Field k] [Finite k] : Prop :=
  ∀ Z : Set (ValuationSubring (K k)), Z.Finite →
    Dense {x : absolute k | ∃ v ∉ Z, ∃ m, PointOver v m x ∧
      ∀ z : Rational.const k, x z.val = z.val ^ ((Nat.card k)^m)}

/-- Geometric Frobenius traces in the algebraic closure of the prime
field at all but finitely many places. No common finite field or
uniform bound on degrees is prescribed. -/
def ThreePointSystem.atPoints (A : ThreePointSystem ℓ p k V ρ) : Prop :=
  ∃ Z : Set (ValuationSubring (K k)), Z.Finite ∧
    ∀ v ∉ Z, ∀ m (g : geometric k), PointOver v m (includeGeo k g * A.lift ^ m) →
      IsIntegral (ZMod ℓ) (A.frobeniusTrace g m)

theorem ThreePointSystem.geometric_trace (A : ThreePointSystem ℓ p k V ρ)
    (d : PointDensity k) (b : A.atPoints) (g : geometric k) :
    IsIntegral (ZMod ℓ) (LinearMap.trace (SeriesClosure ℓ) V (ρ g)) := by
  have := series_residue (k := ZMod ℓ)
  obtain ⟨D,_,_,L,t,c⟩ := A.model
  obtain ⟨Z,f,w⟩ := b
  have n : 0 < finrank (SeriesClosure ℓ) V := lt_of_lt_of_le (by decide) A.rank
  refine trace_of_dense (closed_embedding k) (geometric_normal k) t c A.simple n A.det ?_ g
  apply ((d Z f).preimage (Homeomorph.inv _).isOpenMap).mono
  rintro x ⟨v,h,m,u,a⟩
  obtain ⟨y,e⟩ := A.decompose a
  change x⁻¹ = _ at e
  rw [show x = (includeGeo k y * A.lift^m)⁻¹ by rw [← e,inv_inv]]
  refine ⟨_,A.inverse_transport y m,(projectiveTrace_iff n (A.integral_det y m)).mpr ?_⟩
  apply w _ h
  rw [← e]
  exact u

def PointTraces (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (V : Type) [AddCommGroup V]
    [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (geometric k) V)
    (A : ThreePointSystem ℓ p k V ρ), A.atPoints

theorem PointTraces.simple (h : PointTraces ℓ p)
    (d : ∀ k : Type, ∀ [Field k] [Finite k] [CharP k p], PointDensity k) :
    SimpleTrace ℓ p := by
  intro k _ _ _ V _ _ _ ρ A
  exact A.geometric_trace (d k) (h k V ρ A)

def ClosedPointTraces : Prop := Unbounded (fun ℓ _ p => PointTraces ℓ p)

end CatLib.Frobenius.Deformation
