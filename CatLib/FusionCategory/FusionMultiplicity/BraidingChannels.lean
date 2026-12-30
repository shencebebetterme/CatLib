/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:31:42 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingMatrix
public import CatLib.FusionCategory.FusionMultiplicity.RibbonSymbols
public import CatLib.TensorCategory.Ribbon.ChannelRecognition
import CatLib.LinearAlgebra.ScalarMatrix

/-! # Balancing on the multiplicity spaces of a recoupling model

With rows indexed by incoming vertices the monodromy is the product
of the two crossing matrices in order. This comparison does not require
a choice of duals or algebraic closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace Recoupling

/-- Applying the two crossings gives the product in row order. -/
theorem HasBraidingMatrices.double_slot {A : N.Recoupling k}
    {b : BraidedCategory A.Space}
    {R : ∀ a b c, Matrix (N.Slot a b c) (N.Slot b a c) k}
    (h : A.HasBraidingMatrices b R) (a d c : I) (i : N.Slot a d c) :
    A.slotVertex a d c i ≫ (doubleBraiding (A.simpleLine a) (A.simpleLine d)).hom =
      ∑ j : N.Slot a d c, (R a d c * R d a c) i j • A.slotVertex a d c j := by
  rw [doubleBraiding, Iso.trans_hom, ← Category.assoc, h, Preadditive.sum_comp]
  simp only [Linear.smul_comp, h d a c, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Balancing of the prescribed twists is equivalent to the matrix identities
on every simple channel. This includes the zero-dimensional channels. -/
theorem monodromy_iff (A : N.Recoupling k) (b : BraidedCategory A.Space)
    (B : BraidingSymbols A) (h : A.HasBraidingMatrices b B.R) (θ : I → kˣ) :
    let e : I ≃ SimpleClass A.Space := GradedVec.simpleClassEquiv k
    BraidingTwist.MatchesMonodromy (θ ∘ e.symm) ↔ B.HasMonodromy θ := by
  intro e
  let u (i : I) : (e i).rep ≅ A.simpleLine i := SimpleClass.repOfIso (GradedVec.line k i)
  let L (a d c : I) : Module.Basis (N.Slot a d c) k
      (A.simpleLine c ⟶ A.simpleLine a ⊗ A.simpleLine d) := N.slotBasis k a d c
  rw [BraidingTwist.matchesMonodromy_iff_labels e A.simpleLine u θ L]
  refine forall_congr' fun a => forall_congr' fun d => forall_congr' fun c => ?_
  have E (i : N.Slot a d c) : L a d c i = A.slotVertex a d c i := N.slotBasis_apply k a d c i
  have nx : (θ a : k) * (θ d : k) ≠ 0 := mul_ne_zero (θ a).ne_zero (θ d).ne_zero
  have mul : (θ c : k) • (1 : Matrix (N.Slot a d c) (N.Slot a d c) k) =
      ((θ a : k) * (θ d : k)) • (((θ c / (θ a * θ d) : kˣ) : k) • 1) := by
    rw [smul_smul, Units.val_div_eq_div_val, Units.val_mul, mul_div_cancel₀ _ nx]
  rw [mul, smul_right_inj nx, (L a d c).linearIndependent.matrix_eq_smul_one_iff]
  simp only [E, h.double_slot]

end Recoupling
end CatLib.FusionMultiplicity.Rules
