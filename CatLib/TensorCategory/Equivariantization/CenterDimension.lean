/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:52:57 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CentralizingDimension
public import CatLib.TensorCategory.Equivariantization.CenterComparisonRepresentation
public import CatLib.TensorCategory.Equivariantization.RepLinear

/-! # The intrinsic dimension of the center of an equivariantization (EGNO 8.23.13) -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FusionCenter
open scoped CenterAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- EGNO 8.23.13. The equivariant center centralizes the canonical representation
subcategory, and their dimensions give the full center dimension. -/
theorem centerCategoricalDim_eq_card_sq_mul
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center (EquivariantObject G C)), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (Fintype.card G : k)^2 * categoricalDimOfIso k s := by
  let J := RegularRep.functor k G C
  let F := CenterAction.comparison G C
  exact centerCategoricalDim_of_centralizing_embedding (k := k) (G := G) (C := C) J
    ((RegularRep.frame k G C).fullyFaithful (IsTensorCategory.unit_scalars (k := k) (C := C)))
    F (Functor.FullyFaithful.ofFullyFaithful F)
    (fun V Z => (CenterAction.centralizes_representation k G C Z V).symm) s t

end CatLib.EquivariantObject
