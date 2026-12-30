/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:03:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionKernel
public import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Invertible objects of a center as a group extension

The tensor automorphisms of the identity form the kernel of the
forgetful map. Its image is the kernel of conjugation on tensor
autoequivalence classes. Neither rigidity nor semisimplicity is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Forget the half-braiding but retain the vanishing of the inner class. -/
def forgetToInnerKernel : (Skeleton (Center C))ˣ →* (innerHom k C).ker :=
  (forgetUnits C).codRestrict _ (fun u => (forgetUnits_exact k C _).mpr ⟨u,rfl⟩)

@[simp] theorem forgetToInnerKernel_val (u : (Skeleton (Center C))ˣ) :
    (forgetToInnerKernel k C u).val = forgetUnits C u := rfl

theorem forgetToInnerKernel_surjective : Function.Surjective (forgetToInnerKernel k C) := by
  intro u
  obtain ⟨v,h⟩ := (forgetUnits_exact k C _).mp u.property
  exact ⟨v,Subtype.ext h⟩

/-- Central invertibles modulo lifts of the unit are precisely the kernel
of the homomorphism assigning tensor conjugation to an invertible object. -/
def centralUnitsQuotient :
    (Skeleton (Center C))ˣ ⧸ (unitLifts C).range ≃* (innerHom k C).ker :=
  (QuotientGroup.quotientMulEquivOfEq
    (MonoidHom.mulExact_iff.mp (unitLifts_exact C)).symm).trans
    ((QuotientGroup.quotientKerEquivRange _).trans (MulEquiv.subgroupCongr
      (innerHom_ker k C).symm))

variable [HasScalarEnd k (𝟙_ C)]

/-- The extension need not split, even for a fusion category. -/
def centralUnitsExtension :
    GroupExtension (TensorIdentityAut C) (Skeleton (Center C))ˣ (innerHom k C).ker where
  inl := unitLifts C
  rightHom := forgetToInnerKernel k C
  inl_injective := unitLifts_injective k
  rightHom_surjective := forgetToInnerKernel_surjective k C
  range_inl_eq_ker_rightHom := by
    ext u
    rw [MonoidHom.mem_ker,Subtype.ext_iff]
    exact (unitLifts_exact C u).symm

theorem card_central_units_kernel :
    Nat.card (Skeleton (Center C))ˣ =
      Nat.card (TensorIdentityAut C) * Nat.card (innerHom k C).ker := by
  rw [Nat.card_congr (unitLiftsEquiv k (C := C)).toEquiv,innerHom_ker,
    Subgroup.card_ker_mul_card_range]

theorem subsingleton_central_units_iff :
    Subsingleton (Skeleton (Center C))ˣ ↔
      Subsingleton (TensorIdentityAut C) ∧ Function.Injective (innerHom k C) := by
  rw [← MonoidHom.ker_eq_bot_iff,innerHom_ker,MonoidHom.range_eq_bot_iff,
    ← forgetUnits_injective_iff k]
  constructor
  · intro sub
    exact ⟨fun _ _ _ => sub.elim _ _,MonoidHom.ext fun u =>
      (congrArg (forgetUnits C) (sub.elim u 1)).trans (map_one _)⟩
  · rintro ⟨inj,h⟩
    exact ⟨fun x y => inj (by rw [h]; rfl)⟩

/-- When a lift of the unit is necessarily trivial, each element of the
inner kernel has exactly one central lift up to isomorphism. -/
def centralUnitsEquivInnerKernel [Subsingleton (TensorIdentityAut C)] :
    (Skeleton (Center C))ˣ ≃* (innerHom k C).ker :=
  (MonoidHom.ofInjective ((forgetUnits_injective_iff k (C := C)).mpr inferInstance)).trans
    (MulEquiv.subgroupCongr (innerHom_ker k C).symm)

end CatLib.FusionCenter
