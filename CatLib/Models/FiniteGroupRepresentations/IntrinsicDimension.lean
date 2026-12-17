/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:37:10 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.TensorCategory.Deequivariantization.IntrinsicDimension
public import CatLib.FusionCategory.Dimension.CategoricalImage
public import CatLib.FusionCategory.Dimension.Condensation

/-! # The intrinsic categorical dimension of a finite group representation category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Fintype G] [NeZero (Nat.card G : k)]

/-- De-equivariantizing Rep(G) by itself leaves a category of dimension one.
Thus its intrinsic categorical dimension is |G| in the ground field. -/
theorem globalCategoricalDim (s : ∀ i : SimpleClass (FDRep k G), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = Fintype.card G := by
  let := BraidedFusionCategory.ofExisting k (FDRep k G)
  let F := 𝟭 (FDRep k G)
  let A := (Deequivariantization.algebra F).X
  have et := Deequivariantization.functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.fusion k A et
  let := (RightModules.fusion k A et).rigid
  let := (RightModules.fusion k A et).monoidalPreadditive
  have a : fusionFPDim k A = Nat.card G := by
    change fusionFPDim k (functions k G) = _
    rw [fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis (Pi.basisFun k G)]
  have fp : fusionGlobalFPDim (C := RightModules A) k = 1 := by
    rw [RightModules.globalFPDim k A et, globalFPDim, a, Nat.card_eq_fintype_card, div_self (by positivity)]
  let := SimpleClass.fintype k (RightModules A)
  let t := simpleDoubleDualIso (C := RightModules A) k
  rw [Deequivariantization.categoricalDim_eq_card_mul_modules F s t,
    categoricalDimOfIso_eq_one_of_globalFPDim_eq_one k fp t, mul_one]

end CatLib.FiniteGroupRepresentations
