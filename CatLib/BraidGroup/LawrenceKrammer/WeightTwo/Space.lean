/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Uses the coefficients and parameter argument from quantum-topology 4934c65,
BraidRep/Homological/GenericVerma/Proofs and Lemmas/LawrenceKrammer/HighestWeightVector.
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.HighestVector
public import CatLib.BraidGroup.LawrenceKrammer.QuantumParameters
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-! # The weight-two space of tensor powers of a generic Verma module

The two kinds of tensor basis vectors are the words with two copies of the first lowered
vector and the words with one copy of the second. Count tensor positions from the right.
In position j rescale a vector of level a by s^(-j a). This absorbs the Cartan factors in the
coproduct of the raising operator and leaves a single coefficient at each double site.
Solving for these sites gives an explicit basis of the highest weight space. -/

@[expose] public section

noncomputable section
namespace CatLib.LawrenceKrammer.WeightTwo
open Finsupp

variable {R : Type*} [CommRing R] (q s : Rˣ)

/-- Coordinates in levels (1,1) and (2), before bounding the strand indices. -/
abbrev Space (R : Type*) [CommRing R] := (ℕ × ℕ →₀ R) × (ℕ →₀ R)

/-- Two single lowerings in distinct positions j and k. -/
def W (j k : ℕ) : Space R := (single (j,k) 1, 0)

/-- A double lowering in position j. -/
def D (j : ℕ) : Space R := (0, single j 1)

/-- Only increasing pairs and positions strictly below n occur in n factors. -/
def level (R : Type*) [CommRing R] (n : ℕ) : Submodule R (Space R) :=
  (LinearMap.range (emb (R := R) n)).prod (supported R R (Set.Iio n))

/-- The mixed component of the coproduct action of the raising generator. -/
def mixed : (ℕ × ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun p => single p.2 1 + ((q⁻¹ : Rˣ) : R) ^ 2 • single p.1 1

/-- The raising operator (q − q⁻¹) E restricted to level two. -/
def raising : Space R →ₗ[R] (ℕ →₀ R) :=
  LinearMap.coprod (((s : R) - (s⁻¹ : Rˣ)) • mixed q)
    (raiseTwoCoeff q s • LinearMap.id)

/-- The weight-two highest vectors in n tensor factors. -/
def highest (n : ℕ) : Submodule R (Space R) := level R n ⊓ LinearMap.ker (raising q s)

/-- Highest vector with specified mixed coordinates, scaled by the coefficient of E on v₂. -/
def lift : (ℕ × ℕ →₀ R) →ₗ[R] Space R :=
  LinearMap.prod (raiseTwoCoeff q s • LinearMap.id)
    ((-((s : R) - (s⁻¹ : Rˣ))) • mixed q)

theorem lift_single (j k : ℕ) :
    lift q s (single (j,k) 1) =
      raiseTwoCoeff q s • W j k -
        ((s : R) - (s⁻¹ : Rˣ)) • (D k + ((q⁻¹ : Rˣ) : R) ^ 2 • D j) := by
  apply Prod.ext
  · simp [lift, W, D]
  · change -((s : R) - (s⁻¹ : Rˣ)) • mixed q (single (j,k) 1) = _
    rw [mixed, linearCombination_single, one_smul, neg_smul]
    simp [D, W]

theorem raising_lift (x : ℕ × ℕ →₀ R) : raising q s (lift q s x) = 0 := by
  simp [raising, lift, smul_comm (raiseTwoCoeff q s)]
  rw [← add_smul]
  simp

theorem lift_mem (n : ℕ) (x : Pair n → R) : lift q s (emb n x) ∈ highest q s n := by
  refine ⟨⟨⟨raiseTwoCoeff q s • x, map_smul _ _ _⟩, ?_⟩, raising_lift q s _⟩
  change -((s : R) - (s⁻¹ : Rˣ)) • mixed q (emb n x) ∈ supported R R (Set.Iio n)
  apply Submodule.smul_mem
  rw [emb_apply, map_sum]
  apply Submodule.sum_mem
  intro p _
  rw [map_smul]
  apply Submodule.smul_mem
  simp only [mixed, linearCombination_single, one_smul]
  exact Submodule.add_mem _ (single_mem_supported R _ p.1.2.isLt)
    (Submodule.smul_mem _ _ (single_mem_supported R _ p.1.1.isLt))

variable {K : Type*} [Field K] {q s : Kˣ}

theorem lift_injective (hr : raiseTwoCoeff q s ≠ (0 : K)) :
    Function.Injective (lift q s) := by
  intro x y e
  exact (smul_right_injective _ hr) (congrArg Prod.fst e)

/-- Projection onto the mixed coordinates parametrizes the highest weight space. -/
def equiv (hr : raiseTwoCoeff q s ≠ (0 : K)) (n : ℕ) :
    (Pair n → K) ≃ₗ[K] highest q s n :=
  LinearEquiv.ofBijective
    (((lift q s).comp (emb n)).codRestrict _ (lift_mem q s n)) (by
      constructor
      · exact fun _ _ h => emb_injective n (lift_injective hr (congrArg Subtype.val h))
      · rintro ⟨⟨u,v⟩, ⟨⟨⟨x, hx⟩, -⟩, h⟩⟩
        change emb n x = u at hx
        subst u
        refine ⟨(raiseTwoCoeff q s)⁻¹ • x, Subtype.ext (Prod.ext ?_ ?_)⟩
        · change raiseTwoCoeff q s • emb n ((raiseTwoCoeff q s)⁻¹ • x) = emb n x
          rw [map_smul, smul_inv_smul₀ hr]
        · change ((s : K) - (s⁻¹ : Kˣ)) • mixed q (emb n x) + raiseTwoCoeff q s • v = 0 at h
          change -((s : K) - (s⁻¹ : Kˣ)) • mixed q (emb n ((raiseTwoCoeff q s)⁻¹ • x)) = v
          rw [map_smul, map_smul, smul_comm, neg_smul, eq_neg_of_add_eq_zero_left h, neg_neg,
            inv_smul_smul₀ hr])

@[simp] theorem equiv_apply (hr : raiseTwoCoeff q s ≠ (0 : K)) (n : ℕ) (x : Pair n → K) :
    (equiv hr n x).val = lift q s (emb n x) := rfl

theorem finrank_highest (hr : raiseTwoCoeff q s ≠ (0 : K)) (n : ℕ) :
    Module.finrank K (highest q s n) = n.choose 2 := by
  rw [← (equiv hr n).finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_pair, Nat.choose_two_right]

/-- Algebraic independence excludes the two singular specializations at level two. -/
theorem raiseTwoCoeff_ne_zero [CharZero K] (hind : AlgebraicIndependent ℚ ![(q : K), (s : K)]) :
    raiseTwoCoeff q s ≠ (0 : K) := by
  have hℤ : Function.Injective
      (MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)]) :=
    hind.restrictScalars (R := ℤ) Rat.intCast_injective
  have hne : ((q : K) ^ 2 + 1) * ((s : K) ^ 2 - (q : K) ^ 2) ≠ 0 := fun h => by
    have h' : MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)]
        ((MvPolynomial.X 0 ^ 2 + 1) * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2)) =
          MvPolynomial.eval₂Hom (Int.castRingHom K) ![(q : K), (s : K)] 0 := by
      simpa using h
    have h'' := congrArg (MvPolynomial.eval ![(0 : ℤ), 1]) (hℤ h')
    simp at h''
  intro h
  refine hne ?_
  have hqq : (q : K) * ((q⁻¹ : Kˣ) : K) = 1 := q.mul_inv
  have hss : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := s.mul_inv
  rw [raiseTwoCoeff] at h
  grobner

end CatLib.LawrenceKrammer.WeightTwo
end
