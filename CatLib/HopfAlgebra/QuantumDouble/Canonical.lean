/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:10:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Heisenberg.Linear
public import CatLib.HopfAlgebra.QuantumDouble.CanonicalAntipodes
public import CatLib.HopfAlgebra.QuantumDouble.CanonicalConvolution

/-!
# The canonical tensor of a finite-dimensional Hopf algebra (EGNO 7.14.3–4)

Under the rank-one identification with convolution, the canonical tensor is
the identity endomorphism and its inverse is the antipode. Formula (7.45)
uses `S_H` on the first leg or `S_{H*cop}⁻¹ = S_Hᵗ` on the second.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open HopfAlgebra WithConv Module
open scoped TensorProduct RingTheory.LinearMap

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)

/-- The canonical element of `H ⊗ H*cop`, as a unit for the ordinary tensor
product multiplication. The coopposite changes only the coproduct. -/
def canonical : (H ⊗[k] D)ˣ :=
  Units.map (convEquiv k H).symm.toAlgHom.toMonoidHom (HeisenbergDouble.antipodeUnit k H)⁻¹

/-- The canonical tensor corresponds to the identity map. -/
@[simp] theorem eval_canonical (x : H) : eval k H x (canonical k H).val = x := by
  rw [← convEquiv_apply]
  change (convEquiv k H ((convEquiv k H).symm (toConv LinearMap.id))).ofConv x = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- The convolution inverse corresponds to the antipode. -/
@[simp] theorem eval_canonical_inv (x : H) :
    eval k H x (canonical k H).inv = antipode k x := by
  rw [← convEquiv_apply]
  change (convEquiv k H ((convEquiv k H).symm (toConv (antipode k)))).ofConv x = _
  rw [AlgEquiv.apply_symm_apply]

/-- The dual-basis expression in EGNO, valid for every choice of basis. -/
theorem canonical_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι k H) :
    (canonical k H).val = ∑ i, b i ⊗ₜ[k] toConv (b.coord i) := by
  apply ext k H
  intro x
  rw [eval_canonical, map_sum]
  simp only [eval_tmul]
  exact (b.sum_repr x).symm

omit [FiniteDimensional k H] in
/-- An endomorphism of the first tensor factor acts on the value. -/
theorem eval_map_left (s : H →ₗ[k] H) (z : H ⊗[k] D) (x : H) :
    eval k H x (TensorProduct.map s LinearMap.id z) = s (eval k H x z) := by
  induction z with
  | tmul a φ => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The transpose of the antipode acts on the argument. -/
theorem eval_map_dualAntipode (z : H ⊗[k] D) (x : H) :
    eval k H x (TensorProduct.map LinearMap.id (dualAntipode k H).toLinearMap z) =
      eval k H (antipode k x) z := by
  induction z with
  | tmul a φ => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- EGNO (7.45), first formula: apply the antipode of `H`. -/
theorem canonical_inv_left :
    (canonical k H).inv =
      TensorProduct.map (antipode k) LinearMap.id (canonical k H).val := by
  apply ext k H
  intro x
  rw [eval_canonical_inv, eval_map_left, eval_canonical]

/-- EGNO (7.45), second formula: apply the inverse antipode of the coopposite
dual. This is the ordinary dual antipode, with no involutivity assumption. -/
theorem canonical_inv_right :
    (canonical k H).inv =
      TensorProduct.map LinearMap.id (dualCopAntipode k H).symm.toLinearMap (canonical k H).val := by
  apply ext k H
  intro x
  rw [dualCopAntipode_symm, eval_map_dualAntipode, eval_canonical_inv, eval_canonical]

end CatLib.QuantumDouble
