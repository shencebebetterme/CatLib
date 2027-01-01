/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:55:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.FiniteTransports

/-! # Synchronous Frobenius samples and finite geometric image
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

/-- Approximate a finite list of geometric Galois elements at places of
one common degree, avoiding a prescribed finite exceptional set. -/
def SameDegreeDensity (k : Type) [Field k] [Finite k] : Prop :=
  ∀ Z : Set (ValuationSubring (K k)), Z.Finite →
    ∀ (d : ℕ) (g : Fin d → geometric k) (U : Set (Fin d → absolute k)),
      U ∈ 𝓝 (includeGeo k ∘ g) →
      ∃ m, ∃ y ∈ U, ∀ i, ∃ v ∉ Z, PointOver v m (y i) ∧
        ∀ z : Rational.const k, y i z.val = z.val ^ ((Nat.card k)^m)

namespace ThreePointSystem
variable (A : ThreePointSystem ℓ p k V ρ)

/-- A uniform bound on the number of values per degree. The individual
values need not be algebraic and the sets can vary with the degree. -/
def boundedValues : Prop :=
  ∃ Z : Set (ValuationSubring (K k)), Z.Finite ∧
    UniformValues fun m => {a | ∃ v ∉ Z, ∃ g : geometric k,
      PointOver v m (includeGeo k g * A.lift^m) ∧ A.frobeniusTrace g m = a}

theorem finite_of_bounded (d : SameDegreeDensity k) (h : A.boundedValues) :
    (range ρ).Finite := by
  obtain ⟨D,_,_,L,t,c⟩ := A.model
  obtain ⟨Z,q,b,w⟩ := h
  choose S r a using w
  let T := A.det.toFinset
  let n := finrank (SeriesClosure ℓ) V
  let P (m : ℕ) := ((S m) ×ˢ T).image fun x => x.1 ^ n * x.2
  have u : UniformValues (fun m => (P m : Set (SeriesClosure ℓ))) := by
    refine ⟨b*T.card,fun m => ⟨P m,Finset.card_image_le.trans ?_,Subset.rfl⟩⟩
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ (r _)
  refine finite_of_transports (closed_embedding k) (geometric_normal k) t c A.simple
    (lt_of_lt_of_le (by decide) A.rank) A.det u ?_
  intro z g U hU
  obtain ⟨m,y,l,s⟩ := d Z q z g U hU
  refine ⟨m,y,l,fun i => ?_⟩
  obtain ⟨v,pv,point,eq⟩ := s i
  obtain ⟨x,e⟩ := A.decompose eq
  rw [e] at point ⊢
  refine ⟨_,A.inverse_transport x m,Finset.mem_image.mpr
    ⟨(A.frobeniusTrace x m,LinearMap.det (ρ x)),Finset.mem_product.mpr
      ⟨a _ ⟨v,pv,x,point,rfl⟩,A.det.mem_toFinset.mpr (mem_range_self x)⟩,?_⟩⟩
  have hdet : LinearMap.det (A.transport x m).val = LinearMap.det (ρ x) := by
    rw [transport,Units.val_mul,map_mul,Units.val_pow_eq_pow_val,map_pow,
      MonoidHom.coe_toHomUnits,show LinearMap.det A.unit.unit.val = 1 from A.normalized,
      one_pow,mul_one]
  rw [projectiveTrace,inv_inv,hdet]
  rfl

theorem trace_of_bounded (d : SameDegreeDensity k) (h : A.boundedValues) (g : geometric k) :
    IsIntegral (ZMod ℓ) (LinearMap.trace (SeriesClosure ℓ) V (ρ g)) :=
  integral_of_finite (lt_of_lt_of_le (by decide) A.rank) (A.finite_of_bounded d h) g

end ThreePointSystem

def DegreeTraces (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (V : Type) [AddCommGroup V]
    [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (geometric k) V)
    (A : ThreePointSystem ℓ p k V ρ), A.boundedValues

def BoundedTraces : Prop := Unbounded (fun ℓ _ p => DegreeTraces ℓ p)

end CatLib.Frobenius.Deformation
