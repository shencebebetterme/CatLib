/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Translations by points and the adjoint action as convolution products.
-/
public import Canon.RingTheory.HopfAlgebra.PointDerivation
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
/-! # Translations by points -/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The constant map with the value of a point. -/
def constPoint (g : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.ofId k H).comp g

/-- Constant maps multiply as the points do. -/
theorem constPoint_mul (g h : H →ₐ[k] k) :
    toConv (constPoint (toConv g * toConv h).ofConv) =
      toConv (constPoint g) * toConv (constPoint h) := by
  simp only [constPoint, AlgHom.comp_convMul_distrib]

/-- Right translation is a convolution product. -/
theorem rightShift_eq (g : H →ₐ[k] k) :
    rightShift g = (toConv (AlgHom.id k H) * toConv (constPoint g)).ofConv := by
  refine AlgHom.ext fun f ↦ ?_
  rw [AlgHom.convMul_apply]
  simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) f using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [constPoint, Algebra.smul_def, mul_comm]

/-- An algebra map fixes constant maps. -/
theorem comp_constPoint (φ : H →ₐ[k] H) (g : H →ₐ[k] k) :
    φ.comp (constPoint g) = constPoint g :=
  AlgHom.ext fun f ↦ φ.commutes (g f)

/-- Two right translations compose to the translation by the product. -/
theorem rightShift_comp_rightShift (g h : H →ₐ[k] k) :
    (rightShift g).comp (rightShift h) = rightShift (toConv g * toConv h).ofConv := by
  conv_lhs => rw [rightShift_eq h, AlgHom.comp_convMul_distrib, comp_constPoint, AlgHom.comp_id,
    rightShift_eq g, toConv_ofConv, mul_assoc, ← constPoint_mul]
  rw [rightShift_eq]

/-- Translation by the unit is the identity. -/
theorem rightShift_one :
    rightShift (1 : WithConv (H →ₐ[k] k)).ofConv = AlgHom.id k H := by
  rw [rightShift_eq, show toConv (constPoint (1 : WithConv (H →ₐ[k] k)).ofConv) =
    (1 : WithConv (H →ₐ[k] H)) from WithConv.ofConv_injective (AlgHom.ext fun f ↦ rfl), mul_one]

/-- The inverse point is the inverse in the group of points. -/
theorem toConv_pointInv (g : H →ₐ[k] k) : toConv (pointInv g) = (toConv g)⁻¹ :=
  rfl

end HopfAlgebra
