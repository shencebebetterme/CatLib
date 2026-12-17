/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:56:32 +08:00
-/
module

public import CatLib.AlgebraicGeometry.FiniteRange
public import CatLib.RepresentationTheory.TangentBilinear

/-! # Infinitesimal invariance and finite orbits

A vector annihilated by every infinitesimal operator has finite orbit in
characteristic zero. An infinite range in even one coordinate would supply
a field-valued point and a derivative detecting that coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepresentationTheory.FunctionTangent
open Module

universe u v
variable {k : Type u} [Field k] [CharZero k] {G : Type v} [Group G]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)

/-- Test the orbit by differentiating its matrix coefficients over arbitrary extensions. -/
theorem finite_range_of_vanish (x : V)
    (h : ∀ (K : Type (max u v)) [Field K] [Algebra k K] (t : FunctionTangent k G K)
      (l : K →ₗ[k] k), action ρ t l x = 0) :
    (Set.range fun g => ρ g x).Finite := by
  have fin (φ : Dual k V) : (Set.range (coeff ρ x φ)).Finite := by
    by_contra hi
    obtain ⟨K, _, _, s, d, leib, ne⟩ := exists_derivation_of_infinite_range _ hi
    let t : FunctionTangent k G K := ⟨s, d, leib⟩
    exact ne (diff_coeff_eq_zero ρ t x (h K t) φ)
  let b := Module.finBasis k V
  let F (i : Fin (finrank k V)) := Set.range (coeff ρ x (b.coord i))
  have : ∀ i, Finite (F i) := fun i => (fin (b.coord i)).to_subtype
  let f : Set.range (fun g => ρ g x) → ∀ i, F i := fun y i =>
    ⟨b.coord i y.val, by obtain ⟨g, hg⟩ := y.property; exact ⟨g, congrArg (b.coord i) hg⟩⟩
  apply Finite.of_injective f
  intro y z e
  apply Subtype.ext
  apply b.repr.injective
  exact Finsupp.ext fun i => congrArg Subtype.val (congrFun e i)

/-- An endomorphism commuting with all infinitesimal operators has finitely many conjugates. -/
theorem finite_conjugates_of_commute (p : Module.End k V)
    (hp : ∀ (K : Type (max u v)) [Field K] [Algebra k K] (t : FunctionTangent k G K)
      (l : K →ₗ[k] k) x, action ρ t l (p x) = p (action ρ t l x)) :
    (Set.range fun g => (ρ.linHom ρ) g p).Finite := by
  apply finite_range_of_vanish
  intro K _ _ t l
  ext x
  rw [action_linHom, hp, sub_self, LinearMap.zero_apply]

end CatLib.RepresentationTheory.FunctionTangent
