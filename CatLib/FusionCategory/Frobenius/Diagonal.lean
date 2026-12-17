/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:25:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceTest
public import CatLib.CategoryTheory.Linear.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The inverse trace tensor on multiplicity spaces

For a simple `X`, composition with any row `V ⟶ X` is a scalar functional
on `H_X = (X ⟶ V)`. Testing the first tensor factor against these rows
reduces the flip identity in §8.2 of Hexagon 2612.01644v2 to cyclicity.
This calculation needs a pivot, but does not use sphericity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter Semisimple
open scoped TensorProduct

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] (p : PivotalStructure C) {X Y V : C} [Simple X]

/-- The multiplicity-space rows separate tensors in `H_X ⊗ H_Y`. -/
theorem multiplicity_ext {a b : (X ⟶ V) ⊗[k] (Y ⟶ V)}
    (h : ∀ q : V ⟶ X, TensorProduct.lid k _ ((simplePairing k X V q).rTensor _ a) =
      TensorProduct.lid k _ ((simplePairing k X V q).rTensor _ b)) : a = b := by
  let e := Module.finBasis k (X ⟶ V)
  apply (TensorProduct.equivFinsuppOfBasisLeft e).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  obtain ⟨q, hq⟩ := (simplePairingEquiv k X V).surjective (e.coord i)
  rw [← hq]
  exact h q

variable {ι : Type*} [Fintype ι] {f g : ι → (V ⟶ V)}

/-- Contracting the first tensor factor against a row `q` inserts the rank-one
endomorphism `q ≫ x` on the second. The conversion from trace to Schur
scalar contributes precisely the factor `d(X)⁻¹`. -/
theorem traceDual_contract (h : TraceDual k p f g)
    (x : X ⟶ V) (y : Y ⟶ V) (q : V ⟶ X) :
    ∑ i, simplePairing k X V q (x ≫ f i) • (y ≫ g i) =
      (pivotalDimension k p X)⁻¹ • ((y ≫ q) ≫ x) := by
  have tr (i : ι) : comparisonTrace k p.iso V (f i ≫ q ≫ x) =
      pivotalDimension k p X * simplePairing k X V q (x ≫ f i) := by
    rw [← Category.assoc, comparisonTrace_cyclic, ← Category.assoc, mul_comm]
    exact quantumTrace_comp_simple k (X := X) (p.iso.app X) (x ≫ f i) q
  have hd : pivotalDimension k p X ≠ 0 := simple_quantumDimension_ne_zero k (X := X) (p.iso.app X)
  have eq := h (q ≫ x)
  change ∑ i, comparisonTrace k p.iso V (f i ≫ q ≫ x) • g i = q ≫ x at eq
  simp_rw [tr, mul_smul] at eq
  rw [← Finset.smul_sum] at eq
  rw [Category.assoc, ← eq, Linear.comp_smul, inv_smul_smul₀ hd, Preadditive.comp_sum]
  simp only [Linear.comp_smul]

/-- On two copies of `H_X` the unscaled inverse trace tensor acts as
`d(X)⁻¹` times transposition, for any choice of dual bases. -/
theorem traceDual_flip (h : TraceDual k p f g) (x y : X ⟶ V) :
    ∑ i, (x ≫ f i) ⊗ₜ[k] (y ≫ g i) =
      (pivotalDimension k p X)⁻¹ • (y ⊗ₜ[k] x) := by
  apply multiplicity_ext
  intro q
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  rw [traceDual_contract k p h, simplePairing_apply]
  congr 1
  conv_lhs => lhs; rw [← simpleScalar_smul_id k (y ≫ q)]
  rw [Linear.smul_comp, Category.id_comp]

/-- Distinct simple blocks do not interact: the contraction factors through
a morphism `Y ⟶ X`, which is zero by Schur's lemma. -/
theorem traceDual_off_diagonal [Simple Y] (hne : ¬ Nonempty (Y ≅ X))
    (h : TraceDual k p f g) (x : X ⟶ V) (y : Y ⟶ V) :
    ∑ i, (x ≫ f i) ⊗ₜ[k] (y ≫ g i) = 0 := by
  apply multiplicity_ext
  intro q
  have hz : y ≫ q = 0 := by
    by_contra hn
    let := isIso_of_hom_simple hn
    exact hne ⟨asIso (y ≫ q)⟩
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero]
  rw [traceDual_contract k p h, hz, Limits.zero_comp, smul_zero]

/-- The exterior square `V ⊠ V` in CatLib's linear tensor product.
Reversing the second monoidal product has no effect on these Hom spaces. -/
abbrev exteriorSquare (V : C) := (⟨V, V⟩ : LinearTensorProduct k C C)

/-- The algebra action of `End(V ⊠ V)` by postcomposition on `H_X ⊗ H_Y`. -/
def blockAction (X Y V : C) : End (exteriorSquare k V) →ₐ[k]
    Module.End k ((X ⟶ V) ⊗[k] (Y ⟶ V)) :=
  let src : LinearTensorProduct k C C := ⟨X, Y⟩
  let tgt := exteriorSquare k V
  AlgHom.ofLinearMap
    ((Linear.comp (S := k) src tgt tgt).flip.comp End.linearEquiv.toLinearMap)
    (by
      apply LinearMap.ext
      intro z
      exact Category.comp_id (X := src) (Y := tgt) z)
    (by
      intro a b
      apply LinearMap.ext
      intro z
      exact (Category.assoc (W := src) (X := tgt) z b.asHom a.asHom).symm)

omit [Simple X] [IsAlgClosed k] in
/-- Pure tensors of columns are acted on by applying the two endomorphisms
to the respective columns. -/
theorem blockAction_tmul (x : X ⟶ V) (y : Y ⟶ V)
    (t : (V ⟶ V) ⊗[k] (V ⟶ V)) :
    blockAction k X Y V (End.of t) (x ⊗ₜ[k] y) =
      TensorProduct.map (Linear.leftComp k V x) (Linear.leftComp k V y) t := by
  change LinearTensorProduct.composition (⟨X, Y⟩ : LinearTensorProduct k C C)
    (exteriorSquare k V) (exteriorSquare k V) (x ⊗ₜ[k] y) t = _
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add _ _ h j => rw [map_add, map_add, h, j]

/-- The endomorphism `Ω = D • ∑ i, f i ⊠ g i` for the pivotal trace on `V`. -/
def diagonal (V : C) (D : k) : End (exteriorSquare k V) :=
  End.of (traceTensor k p V D)

/-- The diagonal acts by the scaled flip on the entire tensor square
of the multiplicity space of a simple. -/
theorem diagonal_action (X V : C) [Simple X] (D : k) :
    blockAction k X X V (diagonal k p V D) =
      (D / pivotalDimension k p X) •
        (TensorProduct.comm k (X ⟶ V) (X ⟶ V)).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  rw [diagonal, blockAction_tmul, traceTensor_eq_sum k p D
    (traceDual_traceDualBasis k p (Module.finBasis k (V ⟶ V)))]
  simp only [map_smul, map_sum, TensorProduct.map_tmul, LinearMap.smul_apply,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, Linear.leftComp_apply]
  rw [traceDual_flip k p (traceDual_traceDualBasis k p (Module.finBasis k (V ⟶ V))),
    smul_smul, div_eq_mul_inv]

/-- The square acts by the scalar `(D / d(X))²`. -/
theorem diagonal_sq (X V : C) [Simple X] (D : k) :
    blockAction k X X V (diagonal k p V D ^ 2) =
      (D / pivotalDimension k p X) ^ 2 • 1 := by
  rw [map_pow, diagonal_action, smul_pow]
  congr 1
  apply TensorProduct.ext'
  intro x y
  simp only [sq, Module.End.mul_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    Module.End.one_apply]

/-- All even powers act by the corresponding even power of the dimension ratio. -/
theorem diagonal_even_pow (X V : C) [Simple X] (D : k) (n : ℕ) :
    blockAction k X X V (diagonal k p V D ^ (2 * n)) =
      (D / pivotalDimension k p X) ^ (2 * n) • 1 := by
  rw [pow_mul, map_pow, diagonal_sq, smul_pow, one_pow, pow_mul]

end CatLib.Frobenius
