/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:51:51 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedCenterCriterion
public import CatLib.FusionCategory.Symmetric.DeligneConsequences

/-! # The odd-dimensional case of EGNO 9.13.8

A self-centralizing symmetric subcategory in Z(C) has dimension FPdim(C).
An odd-dimensional symmetric fusion category is Tannakian by
9.9.32, so 9.13.6 applies. EGNO cites an external argument for even dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
universe u
section
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
variable {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- The reverse implication of 9.13.8 for arbitrary odd integral total
dimension, with no additional integrality hypothesis on the objects. -/
theorem groupTheoretical_of_selfCentralizing_of_odd_over
    {A : Type*} [Category* A] [FusionCategory k A] [SymmetricCategory A]
    (F : A ⥤ Center C) [F.Braided] [F.Additive] [IsTensorFunctor k F] [F.Full]
    (self : F.essImage = braidedCentralizer F.essImage) {n : ℕ}
    (dim : fusionGlobalFPDim (C := C) k = n) (odd : Odd n) : IsGroupTheoreticalFusion k C := by
  let := SimpleClass.fintype k A
  let := SimpleClass.fintype k (Center C)
  have square := FusionImage.globalFPDim_sq_of_selfCentralizing k F
    (Functor.FullyFaithful.ofFullyFaithful F) (isMugerNondegenerate_center k) self
  rw [globalFPDim_center k, dim] at square
  have positive := one_le_fusionGlobalFPDim k A
  have adim : fusionGlobalFPDim (C := A) k = n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have lag : IsLagrangianEmbedding k (Center C) F := ⟨isTannakian_of_odd_fpDim_over k adim odd, self⟩
  exact (groupTheoretical_iff_lagrangianRepresentation k).mpr (lag.hasLagrangianRepresentation k F)

end

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local instance : BraidedFusionCategory ℂ (Center C) := BraidedFusionCategory.ofExisting ℂ _

/-- The reverse implication of 9.13.8 for arbitrary odd integral total
dimension, with no additional integrality hypothesis on the objects. -/
theorem groupTheoretical_of_selfCentralizing_of_odd
    {A : Type*} [Category* A] [FusionCategory ℂ A] [SymmetricCategory A]
    (F : A ⥤ Center C) [F.Braided] [F.Additive] [IsTensorFunctor ℂ F] [F.Full]
    (self : F.essImage = braidedCentralizer F.essImage) {n : ℕ}
    (dim : fusionGlobalFPDim (C := C) ℂ = n) (odd : Odd n) : IsGroupTheoreticalFusion ℂ C :=
  groupTheoretical_of_selfCentralizing_of_odd_over ℂ F self dim odd

end CatLib