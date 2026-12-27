/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:28:18 +08:00
-/
module

public import CatLib.Models.SlTwo.OddTwistPolynomial
public import CatLib.RepresentationTheory.Projective.Generated
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # Irreducibility at odd prime parameters
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Bracket
open Module Polynomial

variable {A : ℂˣ} {m : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]

/-- If a subalgebra contains the evaluated twist at prime order, it also
contains the loop, under the two odd-level Chebyshev relations. -/
theorem mem_of_oddTwistPolynomial (hA : IsPrimitiveRoot A (2 * (2*m+1)))
    (hp : (2*m+1).Prime) {x : B}
    (hS : aeval x (Chebyshev.S ℂ ((2*m : ℕ) : ℤ)) = 0)
    (hC : aeval x (Chebyshev.C ℂ ((2*m+1 : ℕ) : ℤ) + 2) = 0)
    {D : Subalgebra ℂ B} (ht : aeval x (oddTwistPolynomial A m) ∈ D) : x ∈ D := by
  obtain ⟨P,hP⟩ := exists_aeval_oddTwistPolynomial hA hS hC hp
  have h : Algebra.adjoin ℂ {aeval x (oddTwistPolynomial A m)} ≤ D :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  exact hP ▸ h (P.aeval_mem_adjoin_singleton ℂ _)

/-- Prime-order irreducibility for arbitrary projective lifts of the
twists of generating curves. A surjective action of the curve algebra
and the two Chebyshev identities suffice. -/
theorem irreducible_of_odd_twists {G ι : Type*} [Group G] {ψ : G → G → ℂˣ}
    (hA : IsPrimitiveRoot A (2 * (2*m+1))) (hp : (2*m+1).Prime)
    (X : ProjectiveRep ψ) (hne : Nontrivial X.V)
    (ρ : B →ₐ[ℂ] Module.End ℂ X.V) (hs : Function.Surjective ρ)
    (a : ι → B) (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    (hS : ∀ i, aeval (ρ (a i)) (Chebyshev.S ℂ ((2*m : ℕ) : ℤ)) = 0)
    (hC : ∀ i, aeval (ρ (a i)) (Chebyshev.C ℂ ((2*m+1 : ℕ) : ℤ) + 2) = 0)
    (ht : ∀ i, ∃ (g : G) (s : ℂ),
      aeval (ρ (a i)) (oddTwistPolynomial A m) = s • X.ρ g) :
    X.toProjectiveRightAction.Irreducible := by
  refine X.irreducible_of_generators hne ρ hs a ha fun i =>
    mem_of_oddTwistPolynomial hA hp (hS i) (hC i) ?_
  obtain ⟨g,s,hg⟩ := ht i
  rw [hg]
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self g)) s

/-- The local data of one twist about `x`. The curve `y` is fixed if it
is disjoint from `x`. For a single intersection the image `z` satisfies
the two punctured-torus skein relations. -/
def IsTwistStep (A : ℂˣ) (x y z : B) : Prop :=
  (Commute x y ∧ z = y) ∨
    ((A : ℂ) • (x*y) - (↑A⁻¹ : ℂ) • (y*x) = ((A : ℂ)^2 - (↑A⁻¹ : ℂ)^2) • z ∧
     (A : ℂ) • (z*x) - (↑A⁻¹ : ℂ) • (x*z) = ((A : ℂ)^2 - (↑A⁻¹ : ℂ)^2) • y)

theorem IsTwistStep.intertwines (hA : IsPrimitiveRoot A (2 * (2*m+1))) (hm : 1 ≤ m)
    {x y z : B} (hs : IsTwistStep A x y z)
    (hS : aeval x (Chebyshev.S ℂ ((2*m : ℕ) : ℤ)) = 0)
    (hC : aeval x (Chebyshev.C ℂ ((2*m+1 : ℕ) : ℤ) + 2) = 0) :
    aeval x (oddTwistPolynomial A m) * y = z * aeval x (oddTwistPolynomial A m) := by
  rcases hs with ⟨ho,rfl⟩ | ⟨h₁,h₃⟩
  · exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
      (aeval_mem_adjoin_singleton ℂ x) ho.symm).symm.eq
  · exact aeval_oddTwistPolynomial_mul hA hS hC hm h₁ h₃

/-- It is enough to check the geometric action on generating curves,
without choosing any special projective normalization of the twists. -/
theorem irreducible_of_curve_relations {G ι : Type*} [Group G] {ψ : G → G → ℂˣ}
    (hA : IsPrimitiveRoot A (2 * (2*m+1))) (hp : (2*m+1).Prime)
    (X : ProjectiveRep ψ) (hne : Nontrivial X.V)
    (ρ : B →ₐ[ℂ] Module.End ℂ X.V) (hs : Function.Surjective ρ)
    (a : ι → B) (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    (hS : ∀ i, aeval (ρ (a i)) (Chebyshev.S ℂ ((2*m : ℕ) : ℤ)) = 0)
    (hC : ∀ i, aeval (ρ (a i)) (Chebyshev.C ℂ ((2*m+1 : ℕ) : ℤ) + 2) = 0)
    (g : ι → G) (z : ι → ι → Module.End ℂ X.V)
    (hg : ∀ i j, X.ρ (g i) * ρ (a j) = z i j * X.ρ (g i))
    (hz : ∀ i j, IsTwistStep A (ρ (a i)) (ρ (a j)) (z i j)) :
    X.toProjectiveRightAction.Irreducible := by
  have hm : 1 ≤ m := by have := hp.two_le; omega
  refine irreducible_of_odd_twists hA hp X hne ρ hs a ha hS hC fun i =>
    ⟨g i,X.eq_smul_of_intertwines (g i) ρ hs a ha (z i) _ (hg i) (fun j => ?_)⟩
  exact (hz i j).intertwines hA hm (hS i) (hC i)

end CatLib.SlTwo.Bracket
