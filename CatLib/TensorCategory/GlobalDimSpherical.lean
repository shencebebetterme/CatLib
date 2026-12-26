/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The global dimension of a fusion category: independence of the duals, and the spherical case.
-/
public import CatLib.FusionCategory.Dimension.SquaredNorm.Fusion
public import CatLib.TensorCategory.SimpleClassSum
public import CatLib.TensorCategory.GlobalDim.Properties
public import CatLib.TensorCategory.Semisimple.Spherical

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The global dimension: independence of the duals, and the spherical case -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Unfold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The scalar `d₊ d₋` computed with `ψ : X ≅ Xᘁᘁ` is the product of the quantum trace of `ψ`
and of that of the dual of `ψ⁻¹`. -/
theorem squaredNormOf_eq [AdmitsFusion k C] {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    squaredNormOf k ψ =
      endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) := by
  unfold squaredNormOf quantumTraceToDoubleDual leftQuantumTrace
  rw [rightAdjointMate_comp_evaluation]

/-- If every isomorphism of `X` with its double dual gives the same scalar `d₊ d₋` as `ψ`, then
the squared norm of `X` is that scalar. -/
theorem squaredNorm_eq_of_forall [AdmitsFusion k C] {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (h : ∀ φ : X ≅ ((Xᘁ : C)ᘁ : C), squaredNormOf k φ = squaredNormOf k ψ) :
    squaredNorm k X = squaredNormOf k ψ := by
  unfold squaredNorm
  exact dite_range_eq_singleton_of_forall _ ψ h

/-- The squared norm of a simple object of a fusion category over an algebraically closed field
is the scalar `d₊ d₋` of any isomorphism with the double dual. -/
theorem squaredNorm_eq_squaredNormOf [IsAlgClosed k] [AdmitsFusion k C] (X : C) [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) : squaredNorm k X = squaredNormOf k ψ :=
  squaredNorm_eq_of_forall k ψ fun φ => by
    rw [squaredNormOf_eq, squaredNormOf_eq]
    exact endScalar_quantumTrace_mul_eq_of_iso k (Iso.refl X) ψ φ

variable (C) in
/-- The global dimension of a fusion category is the sum of the squared norms of the
representatives of the classes of simple objects. -/
theorem globalDim_eq_finsum [AdmitsFusion k C] :
    globalDim k C = ∑ᶠ a : SimpleClass C, squaredNorm k a.rep := by
  unfold globalDim
  exact dite_eq_left ‹AdmitsFusion k C›

end Unfold

section Pairing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- **The squared norm does not depend on the duals.** In a fusion category over an
algebraically closed field, with any right duals, the squared norm of a simple object `X` is
the product of the scalars of the left and the right trace of the identity of `X` with respect
to any two-sided dual `X'` of `X`. -/
theorem squaredNorm_eq_mul_of_exactPairing [RightRigidCategory C] [AdmitsFusion k C] (X : C)
    [Simple X] (X' : C) [ExactPairing X X'] [ExactPairing X' X] {dL dR : k}
    (hL : Pivotal.leftTrace X X' (𝟙 X) = dL • 𝟙 (𝟙_ C))
    (hR : Pivotal.rightTrace X X' (𝟙 X) = dR • 𝟙 (𝟙_ C)) : squaredNorm k X = dL * dR := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : HasScalarEnd k (𝟙_ C) := isSplit_unit k
  have hX : HasScalarEnd k X := isSplit_of_simple k X
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  have key := @SquaredNorm.rightTrace_mul_leftTrace_eq_of_iso k _ C _ _ _ _ _ _ X (Xᘁ : C) X X'
    _ (exactPairingCongrRight ψ) _ _ hX h1 (Iso.refl X)
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq,
    quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace, ← key, hL, hR, h1.coeff_smul_id,
    h1.coeff_smul_id, mul_comm]

/-- In a fusion category over an algebraically closed field, isomorphic simple objects have the
same squared norm. -/
theorem squaredNorm_eq_of_iso [RightRigidCategory C] [AdmitsFusion k C] {X Y : C} [Simple X]
    [Simple Y] (e : X ≅ Y) : squaredNorm k X = squaredNorm k Y := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  obtain ⟨φ⟩ := nonempty_iso_rightDual_rightDual k Y
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNorm_eq_squaredNormOf k Y φ, squaredNormOf_eq,
    squaredNormOf_eq]
  exact (endScalar_quantumTrace_mul_eq_of_iso k e ψ φ).symm

/-- **The global dimension on a system of representatives.** In a fusion category over an
algebraically closed field, for a finite family of simple objects that are pairwise
non-isomorphic and contain an isomorphic copy of every simple object, with any two-sided duals,
the global dimension is the sum over the family of the products of the scalars of the left and
the right trace of the identity. -/
theorem globalDim_eq_sum_of_complete [RightRigidCategory C] [AdmitsFusion k C] {ι : Type*}
    [Fintype ι] (S S' : ι → C) [∀ i, Simple (S i)] [∀ i, ExactPairing (S i) (S' i)]
    [∀ i, ExactPairing (S' i) (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {dL dR : ι → k}
    (hL : ∀ i, Pivotal.leftTrace (S i) (S' i) (𝟙 (S i)) = dL i • 𝟙 (𝟙_ C))
    (hR : ∀ i, Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) = dR i • 𝟙 (𝟙_ C)) :
    globalDim k C = ∑ i, dL i * dR i := by
  rw [globalDim_eq_finsum,
    SimpleClass.finsum_eq_sum_of_complete S hinj hsurj fun a => squaredNorm k a.rep]
  exact Finset.sum_congr rfl fun i _ =>
    (squaredNorm_eq_of_iso k (SimpleClass.rep_iso (S i)).some).trans
      (squaredNorm_eq_mul_of_exactPairing k (S i) (S' i) (hL i) (hR i))

end Pairing

end CatLib.TensorCategory
