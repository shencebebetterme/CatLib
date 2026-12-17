/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! # Calculations with surface invariants (§§4.1–4.3, 5.8) -/

@[expose] public section

namespace CatLib.ModularFunctor

open scoped TensorProduct
open MatrixGroups
open CategoryTheory CategoryTheory.Limits

/-- Glue `M` and `N` along the boundary maps `i,j`. If the boundary reparameterization
`h` extends to a homeomorphism `e` of `M` as expressed by `extendsOnBoundary`,
gluing using `h.hom ≫ j` gives a homeomorphic space (Lemma 4.1.1(ii)). -/
noncomputable def gluingHomeomorph {S M N : TopCat} (i : S ⟶ M) (j : S ⟶ N)
    (h : S ≅ S) (e : M ≅ M) (extendsOnBoundary : i ≫ e.hom = h.hom ≫ i) :
    (pushout i (h.hom ≫ j) : TopCat) ≃ₜ (pushout i j : TopCat) :=
  TopCat.homeoOfIso (asIso (pushout.map i (h.hom ≫ j) i j e.hom (𝟙 N) h.hom
    extendsOnBoundary (Category.comp_id _)))

/-- The scalar in the surgery formula (4.1.2). The link has `n` components, integer
correction exponent `σ` and dimension-weighted evaluation `value`. The unit `D` is
the rank and `anomalyRoot` is the chosen square root of the ratio of Gauss sums. -/
def surgeryScalar {k : Type*} [Field k] (D anomalyRoot : kˣ) (n : ℕ) (σ : ℤ) (value : k) : k :=
  (↑(D ^ (-(n : ℤ) - 1)) : k) * value * (↑(anomalyRoot ^ σ) : k)

/-- Given the additive exponents and multiplicative link evaluations of two split
links, the scalar for their union is `D` times the product (Remark 4.1.14). -/
theorem surgeryScalar_split {k : Type*} [Field k] (D a : kˣ)
    (m n : ℕ) (σ τ : ℤ) (u v : k) :
    surgeryScalar D a (m + n) (σ + τ) (u * v) =
      (D : k) * surgeryScalar D a m σ u * surgeryScalar D a n τ v := by
  have exponents : -((m + n : ℕ) : ℤ) - 1 = 1 + (-(m : ℤ) - 1) + (-(n : ℤ) - 1) := by
    omega
  simp only [surgeryScalar, exponents, zpow_add, zpow_one, Units.val_mul]
  ring

/-- For the two standard generators of the modular group the fourth and cubic relations
in Theorem 4.1.4 hold as equalities of integer matrices of determinant one. -/
theorem standardTorusRelations :
    ModularGroup.S ^ 4 = 1 ∧ (ModularGroup.S * ModularGroup.T) ^ 3 = ModularGroup.S ^ 2 := by
  decide

/-- The trace pairing for the finite set `X` and field `k` from Example 4.3.5 detects
every nonzero function `f`. Multiplication is pointwise and the trace sums its values. -/
theorem finiteSetTrace_separates {k X : Type*} [Field k] [Fintype X] (f : X → k) :
    (∀ g : X → k, ∑ x, f x * g x = 0) ↔ f = 0 :=
  dotProduct_eq_zero_iff

/-- For a point `x` of a finite set `X`, the coproduct duplicates its delta function
in the algebra of `k`-valued functions (Example 4.3.5). -/
theorem comul_delta {k X : Type*} [Field k] [Fintype X] [DecidableEq X] (x : X) :
    Coalgebra.comul (R := k) ((Pi.single x (1 : k) : X → k)) =
      (Pi.single x (1 : k) : X → k) ⊗ₜ[k] (Pi.single x (1 : k) : X → k) := by
  rw [Pi.comul_single (R := k), CommSemiring.comul_apply, TensorProduct.map_tmul]
  rfl

/-- In the Heegaard formula (5.8.1), stabilization increases the genus `g` by one
and multiplies the vacuum pairing `v` by `s₀₀`. The normalization `D * s₀₀ = 1`
makes the result invariant, including the passage from genus zero to genus one. -/
theorem stabilization_scalar {k : Type*} [Field k] {D s₀₀ : k}
    (h : D * s₀₀ = 1) (g : ℕ) (v : k) :
    D ^ ((g : ℤ) + 1 - 1) * (s₀₀ * v) = D ^ ((g : ℤ) - 1) * v := by
  have hD : D ≠ 0 := left_ne_zero_of_mul_eq_one h
  have exponent : (g : ℤ) + 1 - 1 = ((g : ℤ) - 1) + 1 := by omega
  rw [exponent, zpow_add₀ hD, zpow_one, mul_assoc, ← mul_assoc D s₀₀ v, h, one_mul]

end CatLib.ModularFunctor
