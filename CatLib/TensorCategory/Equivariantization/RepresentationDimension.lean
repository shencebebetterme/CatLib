/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:03:36 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.IntrinsicDimension
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension

/-! # Dimensions of representations and equivariant objects -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FusionCenter
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {B : Type*} [Category* B] [FusionCategory k B] [CategoricalGroupAction G B] [TensorGroupAction k G B]
attribute [local instance] FiniteGroupRepresentations.rigid

/-- The product of the intrinsic global dimensions of Rep(G) and Bᴳ is |G|² dim(B). -/
theorem rep_mul_categoricalDim
    (r : ∀ i : SimpleClass (FDRep k G), i.rep ≅ (doubleDual _).obj i.rep)
    (v : ∀ i : SimpleClass (EquivariantObject G B), i.rep ≅ (doubleDual _).obj i.rep)
    (s : ∀ i : SimpleClass B, i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k r * categoricalDimOfIso k v = (Fintype.card G : k)^2 * categoricalDimOfIso k s :=
  (congrArg₂ (· * ·) (FiniteGroupRepresentations.globalCategoricalDim k G r)
    (globalCategoricalDim k G B s v)).trans (by rw [sq, mul_assoc])

end CatLib.EquivariantObject
