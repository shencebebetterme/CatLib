/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proof that the global dimension of the Drinfeld centre of a fusion category is the square of
the global dimension of the category.
-/
public import CatLib.TensorCategory.GlobalDimCenter

@[expose] public section
open CatLib
/-!
# The dimension of the Drinfeld centre: proof

The theorem `CatLib.TensorCategory.globalDim_drinfeldCenter_proved` joins two results on a fusion category
over an algebraically closed field of characteristic zero, neither of which uses a pivotal
structure: the Drinfeld centre is a fusion category
(`CatLib.TensorCategory.DrinfeldCenter.isFusion_of_isFusion_of_charZero`), and its global dimension is the
square of the global dimension of the category (`CatLib.TensorCategory.globalDim_drinfeldCenter_of_isFusion`).
The linear structure of the centre is the one singled out by
`CatLib.TensorCategory.DrinfeldCenter.IsInherited`, and its duals are those of
`CatLib.TensorCategory.DrinfeldCenter.instRigidCategory`; the global dimension does not depend on the
choice of duals.
-/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

/-- The Drinfeld centre of a fusion category over an algebraically closed field of
characteristic zero has an additive and a linear structure inherited from the category; with
every such pair of structures it is a fusion category, and its global dimension is the square
of the global dimension of the category.

Route: the source's proof of Proposition 9.3.4 first takes `C` pivotal, so that the centre is
pivotal (Exercise 7.13.6), applies the forgetful functor to the sum of `d(Z) Z` over the simple
objects of the centre, and uses the induction functor `I`, adjoint to the forgetful functor, with
`d(I(X)) = dim(C) d(X)` (Proposition 9.2.2); it then reduces an arbitrary fusion category to its
pivotalization (Definition 7.21.9) by a formula for equivariantizations (Corollary 8.23.13). That
the centre is a fusion category is its Theorem 9.3.2. Departure: no pivotal structure,
pivotalization or equivariantization is used. The same count is run with the left and the right
dimension of each simple object for a two-sided dual, whose product is the squared norm
(`CatLib.TensorCategory.squaredNorm_eq_mul_of_exactPairing`): the induction of a dual is a two-sided dual of the
induction in the centre, for a pairing weighted by the inverse right dimensions
(`CenterInduction.inductionPairing`); Proposition 9.2.2 becomes
`CenterInduction.rightTrace_id_indObj`, the right dimension of the induction of `X` is `dim(C)`
times that of `X`; the equality of the multiplicities `[F(Z) : X] = [I(X) : Z]`, counted as traces
of double mates, is `CenterInduction.sum_theta_eq_sum_theta'`; the count is
`CenterInduction.sum_leftTrace_mul_rightTrace_drinfeldCenter`; and the three are assembled in
`CatLib.TensorCategory.globalDim_drinfeldCenter_of_isFusion`. Theorem 9.3.2 is
`CatLib.TensorCategory.DrinfeldCenter.isFusion_of_isFusion_of_charZero`, proved not through the projectivity of
`I(1)` in a finite tensor category but by averaging over the simple objects, which makes every
morphism of the centre von Neumann regular
(`CatLib.TensorCategory.DrinfeldCenter.exists_comp_comp_eq_of_isFusion_of_charZero`); both proofs rest on
`dim(C) ≠ 0` (Theorem 7.21.12), here `CatLib.TensorCategory.sum_endScalar_quantumTrace_mul_ne_zero`. The count
is made for an arbitrary choice of duals of the centre; the statement takes the duals of
`CatLib.TensorCategory.DrinfeldCenter.instRigidCategory`. The additive and the linear structure of the centre,
which the source takes for granted, are fixed by `CatLib.TensorCategory.DrinfeldCenter.IsInherited`: the
structure under which the lemmas above are proved is inherited, by
`CatLib.TensorCategory.DrinfeldCenter.isInherited`, and every inherited pair of structures is that one, by
`CatLib.TensorCategory.DrinfeldCenter.IsInherited.preadditive_eq` and
`CatLib.TensorCategory.DrinfeldCenter.IsInherited.linear_eq`. -/
theorem globalDim_drinfeldCenter_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [AdmitsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          AdmitsFusion k (DrinfeldCenter C) ∧
            globalDim k (DrinfeldCenter C) = globalDim k C ^ 2 := by
  refine ⟨⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
    DrinfeldCenter.isInherited k C⟩, fun {P} {L} h => ?_⟩
  obtain rfl : P = DrinfeldCenter.instPreadditive := h.preadditive_eq
  obtain rfl : L = DrinfeldCenter.instLinear k := h.linear_eq
  have hZ : AdmitsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  exact ⟨hZ, globalDim_drinfeldCenter_of_isFusion k C⟩

end CatLib.TensorCategory
