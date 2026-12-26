/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The inclusions of a finite-dimensional Hopf algebra and of its dual in the Drinfeld double, and
the monad that the first induces on representations, with the family of the canonical R-matrix.
-/
public import CatLib.HopfAlgebra.FDRep.InductionOpmonoidal
public import CatLib.HopfAlgebra.DoubleRMatrix

@[expose] public section
/-! # The inclusions in the Drinfeld double -/

open TensorProduct CategoryTheory MonoidalCategory

namespace Hopf.DrinfeldDouble

universe u

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The inclusion `h ↦ 1 ⊗ h` of `H` in its Drinfeld double, a morphism of bialgebras.

See more: egno-tensor-categories p.182 -/
noncomputable def inrBialgHom : H →ₐc[k] DrinfeldDouble k H :=
  BialgHom.ofAlgHom
    (AlgHom.ofLinearMap (inr k H) (inr_one k H) fun a b => (inr_mul_inr k H a b).symm)
    (AlgHom.ext fun a => by
      change (TensorProduct.lid k k).toLinearMap (Dual.counit k H 1 ⊗ₜ[k] Coalgebra.counit a) = _
      simp)
    (AlgHom.ext fun a => (comul_inr k H a).symm)

/-- The inclusion `f ↦ f ⊗ 1` of the linear forms on `H` in its Drinfeld double, whose image is
the Hopf subalgebra `H*cop`.

See more: egno-tensor-categories p.182 -/
noncomputable def dualInclusion : Module.Dual k H →ₗ[k] DrinfeldDouble k H :=
  inl k H ∘ₗ (Dual.linearEquiv k H).symm.toLinearMap

/-- The monad `T(X) = D(H) ⊗_H X` of the adjunction between induction and restriction along the
inclusion, on finite-dimensional representations of `H`: `D(H)` is a right `H`-module through the
inclusion, `H` acts on `D(H) ⊗_H X` by left multiplication, and the unit and the multiplication
are those of `D(H)`.

See more: standard textbooks
Convention: this is the monad alone; its opmonoidal structure is the instance `FDRep.inductionMonadOplaxMonoidal` of the same inclusion. -/
noncomputable abbrev doubleMonad : Monad (FDRep k H) :=
  FDRep.inductionMonad (inrBialgHom k H)

/-- The braiding of the finite-dimensional representations of `D(H)` by the canonical R-matrix
`R = ∑ᵢ eᵢ ⊗ eⁱ`: `c_{U,V} (u ⊗ v) = ∑ᵢ eⁱ v ⊗ eᵢ u`.

See more: egno-tensor-categories p.216 -/
@[instance_reducible]
noncomputable def fdRepBraidedCategory : BraidedCategory (FDRep k (DrinfeldDouble k H)) :=
  FDRep.braidedCategory (isUniversalRMatrix_rMatrix k H)

end Hopf.DrinfeldDouble
