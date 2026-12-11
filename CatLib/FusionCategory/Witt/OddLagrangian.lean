module

public import CatLib.FusionCategory.Witt.PointedCenterCriterion
public import CatLib.FusionCategory.Symmetric.OddDimension

/-! # The odd-dimensional case of EGNO 9.13.8

A self-centralizing symmetric subcategory in Z(C) has dimension FPdim(C).
Over ℂ an odd-dimensional symmetric fusion category is Tannakian by
9.9.32, so 9.13.6 applies. EGNO cites an external argument for even dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local instance : BraidedFusionCategory ℂ (Center C) := BraidedFusionCategory.ofExisting ℂ _

/-- The reverse implication of 9.13.8 for arbitrary odd integral total
dimension, with no additional integrality hypothesis on the objects. -/
theorem groupTheoretical_of_selfCentralizing_of_odd
    {A : Type*} [Category* A] [FusionCategory ℂ A] [SymmetricCategory A]
    (F : A ⥤ Center C) [F.Braided] [F.Additive] [IsTensorFunctor ℂ F] [F.Full]
    (self : F.essImage = braidedCentralizer F.essImage) {n : ℕ}
    (dim : fusionGlobalFPDim (C := C) ℂ = n) (odd : Odd n) : IsGroupTheoreticalFusion ℂ C := by
  let := SimpleClass.fintype ℂ A
  let := SimpleClass.fintype ℂ (Center C)
  have square := FusionImage.globalFPDim_sq_of_selfCentralizing ℂ F
    (Functor.FullyFaithful.ofFullyFaithful F) (isMugerNondegenerate_center ℂ) self
  rw [globalFPDim_center ℂ, dim] at square
  have positive := one_le_fusionGlobalFPDim ℂ A
  have adim : fusionGlobalFPDim (C := A) ℂ = n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have lag : IsLagrangianEmbedding ℂ (Center C) F := ⟨isTannakian_of_odd_fpDim adim odd, self⟩
  exact (groupTheoretical_iff_lagrangianRepresentation ℂ).mpr (lag.hasLagrangianRepresentation ℂ F)

end CatLib
