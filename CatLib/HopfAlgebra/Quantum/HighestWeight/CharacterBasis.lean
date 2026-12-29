/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeylFiniteType

/-! # Formal characters in a weight basis

The multiplicity of a weight counts basis vectors carrying it. This computes the
formal character of a finite product from the characters of its factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

section WeightBasis

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k]
  {D : Datum k I} {R : LatticeDatum D Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module R.AlgebraOf V]
  [IsScalarTower k R.AlgebraOf V]

/-- In a basis of weight vectors the generators `K μ` act diagonally: the coordinate of
`K μ • v` at a basis vector of weight `wt i` is `D.q ^ (wt i μ)` times that of `v`. -/
theorem repr_K_smul_of_mem_weightSpace {ι : Type*} (b : Module.Basis ι k V)
    (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace R V (wt i)) (μ : Λ) (v : V) (i : ι) :
    b.repr (R.toral μ • v) i = ((D.q ^ wt i μ : kˣ) : k) * b.repr v i := by
  classical
  have h : (b.coord i) ∘ₗ (Algebra.lsmul k k V (R.toral μ)) =
      ((D.q ^ wt i μ : kˣ) : k) • b.coord i := by
    refine b.ext fun j => ?_
    have h1 : Algebra.lsmul k k V (R.toral μ) (b j) = ((D.q ^ wt j μ : kˣ) : k) • b j := hb j μ
    rw [LinearMap.comp_apply, h1, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with hji
    · rw [hji]
    · rw [smul_zero, smul_zero]
  have h2 := LinearMap.congr_fun h v
  rw [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    Module.Basis.coord_apply, smul_eq_mul] at h2
  exact h2

/-- If `D.q` is not a root of unity, a vector of weight `c` has zero coordinates, in a basis of
weight vectors, at the basis vectors of the other weights. -/
theorem repr_eq_zero_of_mem_weightSpace {ι : Type*} (hq : ∀ n : ℕ, n ≠ 0 → D.q ^ n ≠ 1)
    (b : Module.Basis ι k V) (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace R V (wt i))
    {c : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace R V c) {i : ι} (hi : wt i ≠ c) :
    b.repr v i = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Λ, ((D.q ^ wt i μ : kˣ) : k) ≠ ((D.q ^ c μ : kˣ) : k) := by
    by_contra hcon
    exact hi (injective_zpow_weight (q := D.q) hq (funext fun μ => not_not.mp fun h => hcon ⟨μ, h⟩))
  have h1 := repr_K_smul_of_mem_weightSpace b wt hb μ v i
  rw [hv μ, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 : (((D.q ^ wt i μ : kˣ) : k) - ((D.q ^ c μ : kˣ) : k)) * b.repr v i = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμ)

/-- If `D.q` is not a root of unity, the dimension of a weight space of a module with a finite
basis of weight vectors is the number of basis vectors of that weight. -/
theorem finrank_weightSpace_of_basis {ι : Type*} [Fintype ι] (hq : ∀ n : ℕ, n ≠ 0 → D.q ^ n ≠ 1)
    (b : Module.Basis ι k V) (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace R V (wt i))
    (c : Λ →+ ℤ) :
    Module.finrank k (weightSpace R V c) = Nat.card {i // wt i = c} := by
  classical
  have hspan : weightSpace R V c =
      Submodule.span k (Set.range fun i : {i // wt i = c} => b i) := by
    refine le_antisymm (fun v hv => ?_) ?_
    · rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : wt i = c
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [repr_eq_zero_of_mem_weightSpace hq b wt hb hv hi, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact hi ▸ hb i
  have hli : LinearIndependent k fun i : {i // wt i = c} => b i :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [hspan, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- If `D.q` is not a root of unity, the formal character of a module with a finite basis of
weight vectors is the sum of the exponentials of the weights of the basis vectors. -/
theorem character_eq_sum_of_basis {ι : Type*} [Fintype ι] (hq : ∀ n : ℕ, n ≠ 0 → D.q ^ n ≠ 1)
    (b : Module.Basis ι k V) (wt : ι → Λ →+ ℤ) (hb : ∀ i, b i ∈ weightSpace R V (wt i)) :
    character R V = ∑ i, AddMonoidAlgebra.single (wt i) (1 : ℤ) := by
  classical
  have : FiniteDimensional k V := Module.Finite.of_basis b
  apply AddMonoidAlgebra.coeff_injective
  ext c
  rw [coeff_character hq, finrank_weightSpace_of_basis hq b wt hb, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end WeightBasis

section Pi

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k]
  {D : Datum k I} {R : LatticeDatum D Λ}
variable {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ j, AddCommGroup (M j)]
  [∀ j, Module k (M j)] [∀ j, Module R.AlgebraOf (M j)] [∀ j, IsScalarTower k R.AlgebraOf (M j)]

/-- A weight space of a product of modules is the product of the weight spaces of the
factors. -/
def weightSpacePiEquiv (c : Λ →+ ℤ) :
    weightSpace R (∀ j, M j) c ≃ₗ[k] ∀ j, weightSpace R (M j) c where
  toFun v := fun j => ⟨v.1 j, fun μ => congrFun (v.2 μ) j⟩
  invFun w := ⟨fun j => (w j).1, fun μ => funext fun j => (w j).2 μ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `D.q` is not a root of unity, the formal character of a finite product of
finite-dimensional modules is the sum of the formal characters of the factors. -/
theorem character_pi [∀ j, FiniteDimensional k (M j)] (hq : ∀ n : ℕ, n ≠ 0 → D.q ^ n ≠ 1) :
    character R (∀ j, M j) = ∑ j, character R (M j) := by
  apply AddMonoidAlgebra.coeff_injective
  ext c
  rw [coeff_character hq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    (weightSpacePiEquiv M c).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => (coeff_character hq c).symm

end Pi

end CatLib.QuantumGroup
