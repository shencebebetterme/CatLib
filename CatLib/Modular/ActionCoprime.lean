/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:20:33 +08:00
-/
module

public import CatLib.Modular.CoherentFibers
public import CatLib.FusionCategory.Center.IdentityAut

/-! # Coprime lifting criteria for actions on modular data

There are two different groups to check. The simple kernel governs
multiplication on classes. Tensor automorphisms of the identity govern
existence and uniqueness of coherence *over each fixed class lift*.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv

open CategoryTheory BraidedAutEquivClass FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {r : RibbonStructure C} {G : Type (max u v)} [Group G] [Finite G]
    (ρ : G →* ModularDataEquiv k r r)

theorem actionLifts_iff_class_of_coprime
    (cop : Nat.Coprime (Nat.card G) (Nat.card (TensorIdentityAut C))) :
    ActionLifts ρ ↔ Nonempty (ClassLift ρ) := by
  rw [actionLifts_iff_coherentClasses]
  exact (coherentEquivOfCoprime ρ cop).nonempty_congr

/-- No condition on the commutativity of the kernel is needed. -/
theorem actionLifts_iff_pointwise_of_coprime
    (ker : Nat.Coprime (Nat.card G) (Nat.card (simpleKernel k C)))
    (aut : Nat.Coprime (Nat.card G) (Nat.card (TensorIdentityAut C))) :
    ActionLifts ρ ↔ Pointwise ρ :=
  ⟨ActionLifts.pointwise,fun h =>
    (actionLifts_iff_class_of_coprime ρ aut).mpr (classLift_of_coprime h ker.symm)⟩

/-- In characteristic zero for nondegenerate braidings the second order
can instead be read from the group of invertible objects. -/
theorem actionLifts_iff_pointwise_of_nondegenerate [CharZero k] (nd : IsMugerNondegenerate C)
    (ker : Nat.Coprime (Nat.card G) (Nat.card (simpleKernel k C)))
    (inv : Nat.Coprime (Nat.card G) (Nat.card (Skeleton C)ˣ)) :
    ActionLifts ρ ↔ Pointwise ρ := by
  apply actionLifts_iff_pointwise_of_coprime ρ ker
  rwa [← Nat.card_congr (TensorIdentityAut.monodromyEquiv k nd).toEquiv]

/-- If only the coefficient order is coprime, multiplication on classes
may still be obstructed. For abelian kernel degree two is then exact. -/
theorem actionLifts_iff_obstruction₂_of_coprime
    [IsMulCommutative (r.autoToData k).ker]
    (aut : Nat.Coprime (Nat.card G) (Nat.card (TensorIdentityAut C))) :
    ActionLifts ρ ↔ ∃ h : Pointwise ρ, actionObstruction₂ h = 0 := by
  rw [actionLifts_iff_class_of_coprime ρ aut]
  constructor
  · rintro ⟨τ⟩
    exact ⟨pointwise_of_classLift τ,(actionObstruction₂_eq_zero_iff _).mpr ⟨τ⟩⟩
  · rintro ⟨h,z⟩
    exact (actionObstruction₂_eq_zero_iff h).mp z

end CatLib.ModularDataEquiv
