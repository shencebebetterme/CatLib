/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.GrothendieckGroup
public import CatLib.HopfAlgebra.Quantum.Cartan.Highest
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section
namespace CatLib

open TensorProduct

namespace QuantumGroup.QuantumAffine

variable {I : Type} (C : CartanDatum I) (q : ℂˣ) [Fintype I] [DecidableEq I]

/-- The element `∑_{i ∈ l} α_i + α_j` of the root lattice. -/
def pathSum (l : List I) (j : I) : I → ℤ :=
  fun x => (l.count x : ℤ) + if x = j then 1 else 0

/-- Adding the simple roots of `l` to `α_j`, from the last to the first, passes through roots
only and ends at the highest root `θ`: the root vector of `θ` is then a multiple of
`[e_{i_1}, [e_{i_2}, …, [e_{i_k}, e_j] ⋯ ]]`. -/
def IsHighestRootPath (l : List I) (j : I) : Prop :=
  (∀ l', l' <:+ l → pathSum l' j ∈ C.roots) ∧ pathSum l j = C.highestRoot

/-- The operator `w_i^s : a ↦ x^s_{i,0} a - k_i^s a k_i^{-s} x^s_{i,0}`. -/
noncomputable def wOperator (s : ℤˣ) (i : I) (a : QuantumAffine C q) : QuantumAffine C q :=
  x C q s i 0 * a - k C q s i * a * k C q (-s) i * x C q s i 0

/-- The element `k_θ^s` of a path to the highest root, where `k_θ` is the product of the `k_i`
with the coefficients of `θ` as exponents. -/
noncomputable def kTheta (l : List I) (j : I) (s : ℤˣ) : QuantumAffine C q :=
  (kMonomial C q (Finsupp.equivFunOnFinite.symm fun x => (s : ℤ) * pathSum l j x) :
    (QuantumAffine C q)ˣ)

/-- Beck's image of the Drinfeld–Jimbo generator `e_0`, up to a nonzero factor:
`w⁻_{i_1} ⋯ w⁻_{i_k}(x^-_{j,1}) k_θ⁻¹`. -/
noncomputable def eZero (l : List I) (j : I) : QuantumAffine C q :=
  l.foldr (wOperator C q (-1)) (x C q (-1) j 1) * kTheta C q l j (-1)

/-- Beck's image of the Drinfeld–Jimbo generator `f_0`, up to a nonzero factor:
`k_θ w⁺_{i_1} ⋯ w⁺_{i_k}(x^+_{j,-1})`. -/
noncomputable def fZero (l : List I) (j : I) : QuantumAffine C q :=
  kTheta C q l j 1 * l.foldr (wOperator C q 1) (x C q 1 j (-1))

/-- `T` is the tensor product `V ⊗ W` for the Drinfeld–Jimbo coproduct
`Δ e = e ⊗ k + 1 ⊗ e`, `Δ f = f ⊗ 1 + k⁻¹ ⊗ f`, `Δ k = k ⊗ k`: an identification of `T` with the
vector space `V ⊗ W` under which the generators `e_i = x^+_{i,0}`, `f_i = x^-_{i,0}`, `k_i` and
`e_0`, `f_0`, with `k_0 = k_θ⁻¹`, act by these formulas, `e_0` and `f_0` being taken along some
path to the highest root.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
See more: chari-a-n-pressley-quantum-affine-algebras p.8
Convention: the formulas are homogeneous in `e_0` and `f_0`, so the nonzero factors in their images in the new realisation are dropped. -/
def IsTensorProduct (V W T : TypeOneModule C q) : Prop :=
  ∃ (l : List I) (j : I), IsHighestRootPath C l j ∧ ∃ φ : V ⊗[ℂ] W ≃ₗ[ℂ] T, ∀ (v : V) (w : W),
    (∀ i, x C q 1 i 0 • φ (v ⊗ₜ w) =
      φ ((x C q 1 i 0 • v) ⊗ₜ (k C q 1 i • w) + v ⊗ₜ (x C q 1 i 0 • w))) ∧
    (∀ i, x C q (-1) i 0 • φ (v ⊗ₜ w) =
      φ ((x C q (-1) i 0 • v) ⊗ₜ w + (k C q (-1) i • v) ⊗ₜ (x C q (-1) i 0 • w))) ∧
    (∀ s i, k C q s i • φ (v ⊗ₜ w) = φ ((k C q s i • v) ⊗ₜ (k C q s i • w))) ∧
    eZero C q l j • φ (v ⊗ₜ w) =
      φ ((eZero C q l j • v) ⊗ₜ (kTheta C q l j (-1) • w) + v ⊗ₜ (eZero C q l j • w)) ∧
    fZero C q l j • φ (v ⊗ₜ w) =
      φ ((fZero C q l j • v) ⊗ₜ w + (kTheta C q l j 1 • v) ⊗ₜ (fZero C q l j • w))

end QuantumGroup.QuantumAffine
