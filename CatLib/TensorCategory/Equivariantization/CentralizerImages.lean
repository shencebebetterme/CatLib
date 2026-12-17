/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:04:11 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CentralizingImages
public import CatLib.FusionCategory.Deligne.CenterCriterion
public import CatLib.Models.FiniteGroupRepresentations.IntrinsicDimension
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.Equivariantization.CenterCategoricalDimension

/-! # Center dimensions from centralizing embeddings in an equivariantization -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
attribute [local instance] centerRigid FusionCategory.center
variable [CategoricalGroupAction G (Center C)] [TensorGroupAction k G (Center C)]
local notation "T" => EquivariantObject G C
local notation "E" => EquivariantObject G (Center C)
local instance : BraidedFusionCategory k (Center T) := .ofExisting k _

/-- The dimensions of Rep(G) and the equivariantized center add up multiplicatively
to the FP dimension of Z(Cᴳ). Thus commuting fully faithful images are centralizers. -/
theorem centerEssImage_iff_centralizes
    (J : FDRep k G ⥤ Center T) [J.Additive] [J.Linear k] [J.Monoidal] (jj : J.FullyFaithful)
    (F : E ⥤ Center T) [F.Additive] [F.Linear k] [F.Monoidal] (ff : F.FullyFaithful)
    (comm : ∀ V Z, Centralizes (J.obj V) (F.obj Z)) (W : Center T) :
    F.essImage W ↔ ∀ V, Centralizes (J.obj V) W := by
  apply FusionImage.centralizer_of_globalFPDim k J jj F ff (isMugerNondegenerate_center k) comm _ W
  rw [FiniteGroupRepresentations.globalFPDim, Nat.card_eq_fintype_card,
    globalFPDim k G (Center C), FusionCenter.globalFPDim_center, FusionCenter.globalFPDim_center,
    globalFPDim k G C]
  ring

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local instance] FiniteGroupRepresentations.rigid
/-- Intrinsic dimensions of the two complementary images. -/
theorem centerCategoricalDim_mul_images
    (J : FDRep k G ⥤ Center T) [J.Additive] [J.Linear k] [J.Monoidal] (jj : J.FullyFaithful)
    (F : E ⥤ Center T) [F.Additive] [F.Linear k] [F.Monoidal] (ff : F.FullyFaithful)
    (comm : ∀ V Z, Centralizes (J.obj V) (F.obj Z))
    (r : ∀ i : SimpleClass (FDRep k G), i.rep ≅ (doubleDual _).obj i.rep)
    (v : ∀ i : SimpleClass E, i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center T), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = categoricalDimOfIso k r * categoricalDimOfIso k v :=
  FusionImage.categoricalDim_mul_of_centralizer (A := FDRep k G) (B := E) («E» := Center T) k J jj F ff
    (isMugerNondegenerate_center k) (centerEssImage_iff_centralizes J jj F ff comm) r v t

end CatLib.EquivariantObject
