/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:21:38 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # The hyperbolic representation of SL

An element acts on the first isotropic summand by the standard action
and on the second by the conjugate dual. Both summands have determinant
one, and the pairing between the summands is preserved.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary

open Matrix
open scoped Matrix MatrixGroups

variable (r : ℕ) (F : Type*) [Field F] [StarRing F]

/-- Gram matrix of the standard hyperbolic Hermitian form. -/
def hyperbolicForm : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F := fromBlocks 0 1 1 0

theorem hyperbolicForm_hermitian : (hyperbolicForm r F)ᴴ = hyperbolicForm r F := by
  simp [hyperbolicForm, fromBlocks_conjTranspose]

omit [StarRing F] in
theorem hyperbolicForm_unit : IsUnit (hyperbolicForm r F) := by
  have sq : hyperbolicForm r F * hyperbolicForm r F = 1 := by
    simp [hyperbolicForm, fromBlocks_multiply]
  exact ⟨⟨_,_,sq,sq⟩,rfl⟩

/-- The standard action and its conjugate dual. -/
def hyperbolic : SL(r,F) →* Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F where
  toFun g := fromBlocks g.val 0 0 g⁻¹.valᴴ
  map_one' := by simp
  map_mul' a b := by simp [fromBlocks_multiply]

theorem hyperbolic_injective : Function.Injective (hyperbolic r F) :=
  fun _ _ h => Subtype.ext (fromBlocks_inj.mp h).1

variable {r F}

theorem hyperbolic_det (g : SL(r,F)) : (hyperbolic r F g).det = 1 := by
  simp [hyperbolic,det_fromBlocks_zero₂₁,-SpecialLinearGroup.coe_inv]

theorem hyperbolic_preserves (g : SL(r,F)) :
    (hyperbolic r F g)ᴴ * hyperbolicForm r F * hyperbolic r F g = hyperbolicForm r F := by
  simp [hyperbolic, hyperbolicForm, fromBlocks_conjTranspose, fromBlocks_multiply,
    ← Matrix.conjTranspose_mul, ← SpecialLinearGroup.coe_mul, -SpecialLinearGroup.coe_inv]

end CatLib.Unitary
