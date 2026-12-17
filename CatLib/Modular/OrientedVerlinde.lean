/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:58:54 +08:00
-/
module

public import CatLib.Modular.OrientedHopfLink
public import CatLib.Modular.HopfLinkEquiv

/-! # Fusion and the oriented Hopf-link table

For BK 3.1.12–14, dualize the spectral label, keeping the input colors
and the output color of the tensor product in their original order.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory Matrix
open scoped Classical TensorProduct

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C) (hm : r.IsModular k)

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "B" => hopfLinkMatrix k r
local notation "d" => ribbonSimpleDimensionOver k r
local notation "D" => ∑ a : L, d a ^ 2
local notation "u" => fusionUnitClass (C := C) k

omit [Fintype L] in
/-- The vacuum column of the oriented matrix is the dimension vector. -/
theorem hopfLink_vacuum (i : L) : B i u = d i := by
  change S (fusionDualClass k i) u = _
  rw [r.sMatrix_comm k, sMatrix_vacuum_over, ribbonSimpleDimension_dual_over]

include hm

/-- Interchanging the colors of the oriented Hopf link preserves its value. -/
theorem hopfLinkMatrix_comm (i j : L) : B i j = B j i :=
  congrArg (fun A : Matrix L L k => A j i) (hopfLinkMatrix_transpose k r hm)

/-- Spectral coordinates are the ratios in BK's original orientation. -/
theorem hopfLinkEquiv_entry (i j : L) :
    hopfLinkEquiv k r hm (1 ⊗ₜ[ℤ] GrothendieckRing.of i.rep) j = B i j / B u j := by
  rw [hopfLinkMatrix_comm k r hm i j, hopfLinkMatrix_comm k r hm u j,
    hopfLink_vacuum, hopfLinkEquiv_simple]
  rfl

/-- BK 3.1.13. Diagonalization with the dual row and column-input fusion
matrices. The scalar used to normalize the link cancels in conjugation. -/
theorem hopfLink_fusion_conjugation (i : L) :
    B * (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep) * B⁻¹ =
      diagonal (fun a => B i a / B u a) := by
  have e : B * (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep) =
      diagonal (fun a => B i a / B u a) * B := by
    ext a b
    rw [diagonal_mul, hopfLinkMatrix_comm k r hm i a, hopfLinkMatrix_comm k r hm u a,
      hopfLink_vacuum]
    change (S * (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep))
      (fusionDualClass k a) b = _
    rw [sMatrix_mul_fusionMatrix_over, diagonal_mul, ribbonSimpleDimension_dual_over]
    rfl
  have unit := (hopfLinkMatrix_isUnit_iff k r).mpr (isUnit_sMatrix_over k r hm)
  rw [e, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unit), mul_one]

/-- BK 3.1.14 in the unnormalized convention. Dualize only the output
in the numerator. The common denominator is the vacuum row. -/
theorem hopfLink_verlinde (i j m : L) :
    D * (fusionMultiplicity k i.rep j.rep m.rep : k) =
      ∑ a : L, B i a * B j a * B (fusionDualClass k m) a / B u a := by
  rw [categorical_verlinde_over k r hm]
  let dual := (fusionDualClass_involutive (C := C) k).toPerm _
  refine (Equiv.sum_comp dual
    (fun a => S a i * S a j * S a (fusionDualClass k m) / d a)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [hopfLinkMatrix_comm k r hm i a, hopfLinkMatrix_comm k r hm j a,
    hopfLinkMatrix_comm k r hm (fusionDualClass k m) a, hopfLinkMatrix_comm k r hm u a,
    hopfLink_vacuum]
  change _ / d (fusionDualClass k a) = _
  rw [ribbonSimpleDimension_dual_over]
  rfl

omit hm in
/-- BK 3.1.21. Each entry divided by its column dimension is integral
because it evaluates an integral fusion-ring element at a character. -/
theorem hopfLink_entry_isIntegral (i j : L) : IsIntegral ℤ (B i j / d j) := by
  change IsIntegral ℤ (S (fusionDualClass k i) j / d j)
  rw [r.sMatrix_comm k]
  exact hopfLinkRatio_isIntegral_over k r j (fusionDualClass k i)

end CatLib.FusionCenter
