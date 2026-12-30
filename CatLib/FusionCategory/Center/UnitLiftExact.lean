/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 09:33:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SkeletonUnits
public import CatLib.FusionCategory.Center.UnitLiftTensor
public import CatLib.FusionCategory.Center.Invertible
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Coset.Basic

/-! # The kernel of forgetting an invertible half-braiding

The sequence from tensor automorphisms of the identity to central
invertibles and then to the invertibles of the base is exact in any
monoidal category. If the category is linear with scalar endomorphisms
of the tensor unit, then the first map is also injective. Thus every nonempty fiber has the same parameters as the
central lifts of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Inverting a tensor automorphism also inverts its central lift of the unit. -/
theorem TensorIdentityAut.isTensorInvertible_centralUnit {C : Type*} [Category* C]
    [MonoidalCategory C] (s : TensorIdentityAut C) : IsTensorInvertible s.centralUnit := by
  refine ⟨(s⁻¹).centralUnit, ⟨centralUnitMulIso _ _ ≪≫ ?_⟩, ⟨centralUnitMulIso _ _ ≪≫ ?_⟩⟩
  · rw [mul_inv_cancel]
    exact centralUnitOneIso
  · rw [inv_mul_cancel]
    exact centralUnitOneIso

namespace FusionCenter
variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- Forget an invertible half-braiding. -/
def forgetUnits : (Skeleton (Center C))ˣ →* (Skeleton C)ˣ :=
  Units.map (Skeleton.monoidHom (Center.forget C))

/-- Equip the tensor unit with the half-braiding of a tensor automorphism. -/
def unitLifts : TensorIdentityAut C →* (Skeleton (Center C))ˣ :=
  MonoidHom.mk' (fun s => s.isTensorInvertible_centralUnit.classOf) fun s t => by
    rw [← IsTensorInvertible.classOf_tensor]
    exact (IsTensorInvertible.classOf_eq_iff _ _).mpr ⟨(centralUnitMulIso _ _).symm⟩

variable {C}

@[simp] theorem forgetUnits_classOf {X : Center C} (h : IsTensorInvertible X) :
    forgetUnits C h.classOf = (h.map (Center.forget C)).classOf :=
  IsTensorInvertible.map_classOf _ _

@[simp] theorem forgetUnits_unitLifts (s : TensorIdentityAut C) :
    forgetUnits C (unitLifts C s) = 1 := by
  change forgetUnits C s.isTensorInvertible_centralUnit.classOf = _
  rw [forgetUnits_classOf]
  exact (IsTensorInvertible.classOf_eq_one_iff _).mpr ⟨Iso.refl _⟩

/-- Exactness at the group of central invertibles, with no linearity,
rigidity or finiteness assumptions. -/
theorem unitLifts_exact (C : Type*) [Category* C] [MonoidalCategory C] :
    Function.MulExact (unitLifts C) (forgetUnits C) := by
  intro u
  constructor
  · obtain ⟨Z,h,rfl⟩ := IsTensorInvertible.exists_rep u
    rw [forgetUnits_classOf,IsTensorInvertible.classOf_eq_one_iff]
    rintro ⟨e⟩
    obtain ⟨s,⟨i⟩⟩ := exists_centralUnit Z e
    exact ⟨s,(IsTensorInvertible.classOf_eq_iff s.isTensorInvertible_centralUnit h).mpr ⟨i.symm⟩⟩
  · rintro ⟨s,rfl⟩
    exact forgetUnits_unitLifts s

/-- An invertible object admits a half-braiding precisely when its
class belongs to the image of the forgetful homomorphism. -/
theorem mem_forgetUnits_range_iff {X : C} (hx : IsTensorInvertible X) :
    hx.classOf ∈ (forgetUnits C).range ↔ Nonempty (HalfBraiding X) := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨Z,hZ,rfl⟩ := IsTensorInvertible.exists_rep u
    rw [forgetUnits_classOf,IsTensorInvertible.classOf_eq_iff] at h
    exact ⟨transportHalfBraiding Z.2 h.some⟩
  · rintro ⟨b⟩
    let Z : Center C := ⟨X,b⟩
    have h := (invertible_iff Z).mpr hx
    exact ⟨h.classOf,forgetUnits_classOf h⟩

/-- A central lift commutes with every invertible object of the base. -/
theorem forgetUnits_range_le_center (C : Type*) [Category* C] [MonoidalCategory C] :
    (forgetUnits C).range ≤ Subgroup.center (Skeleton C)ˣ := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨Z,hZ,rfl⟩ := IsTensorInvertible.exists_rep u
  apply Subgroup.mem_center_iff.mpr
  intro v
  obtain ⟨X,hX,rfl⟩ := IsTensorInvertible.exists_rep v
  rw [forgetUnits_classOf,← IsTensorInvertible.classOf_tensor,
    ← IsTensorInvertible.classOf_tensor,IsTensorInvertible.classOf_eq_iff]
  exact ⟨(Z.2.β X).symm⟩

theorem reflect_invertible_iso (inj : Function.Injective (forgetUnits C))
    {Z W : Center C} (hZ : IsTensorInvertible Z) (hW : IsTensorInvertible W)
    (i : Z.1 ≅ W.1) : Nonempty (Z ≅ W) := by
  apply (hZ.classOf_eq_iff hW).mp
  apply inj
  rw [forgetUnits_classOf,forgetUnits_classOf,IsTensorInvertible.classOf_eq_iff]
  exact ⟨i⟩

end FusionCenter

namespace FusionCenter
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [HasScalarEnd k (𝟙_ C)]
include k

theorem unitLifts_injective : Function.Injective (unitLifts C) := by
  intro s t e
  exact eq_of_centralUnit_iso (k := k) _ _
    ((IsTensorInvertible.classOf_eq_iff s.isTensorInvertible_centralUnit
      t.isTensorInvertible_centralUnit).mp e).some

/-- The tensor automorphism group is precisely the kernel of the
forgetful homomorphism on invertible classes. -/
def unitLiftsEquiv : TensorIdentityAut C ≃* (forgetUnits C).ker := by
  let f := (unitLifts C).codRestrict (forgetUnits C).ker (fun s => forgetUnits_unitLifts s)
  refine MulEquiv.ofBijective f ⟨fun _ _ e => unitLifts_injective k (congrArg Subtype.val e),?_⟩
  intro u
  obtain ⟨s,h⟩ := (unitLifts_exact C u.val).mp u.property
  exact ⟨s,Subtype.ext h⟩

@[simp] theorem unitLiftsEquiv_val (s : TensorIdentityAut C) :
    (unitLiftsEquiv k s).val = unitLifts C s := rfl

/-- Choosing one invertible central lift parametrizes all its companions
by tensor automorphisms of the identity. -/
def liftFiberEquiv (u : (Skeleton (Center C))ˣ) :
    TensorIdentityAut C ≃ {v // forgetUnits C v = forgetUnits C u} :=
  (unitLiftsEquiv k).toEquiv.trans ((forgetUnits C).fiberEquivKer u).symm

@[simp] theorem liftFiberEquiv_val (u : (Skeleton (Center C))ˣ) (s : TensorIdentityAut C) :
    (liftFiberEquiv k u s).val = u * unitLifts C s := rfl

theorem forgetUnits_injective_iff :
    Function.Injective (forgetUnits C) ↔ Subsingleton (TensorIdentityAut C) := by
  constructor
  · intro i
    exact ⟨fun s t => unitLifts_injective k (i
      ((forgetUnits_unitLifts s).trans (forgetUnits_unitLifts t).symm))⟩
  · intro sub
    refine (injective_iff_map_eq_one _).mpr fun u h => ?_
    obtain ⟨s,rfl⟩ := (unitLifts_exact C u).mp h
    rw [sub.elim s 1,map_one]

/-- The pointwise unit criterion for a unique central structure. -/
theorem unique_unit_lift_iff :
    (∀ Z : Center C, Nonempty (Z.1 ≅ 𝟙_ C) → Nonempty (Z ≅ 𝟙_ (Center C))) ↔
      Subsingleton (TensorIdentityAut C) := by
  rw [← forgetUnits_injective_iff k,forgetUnits,IsTensorInvertible.map_injective_iff]
  constructor
  · exact fun h Z _ e => h Z e
  intro h Z e
  have inv := isTensorInvertible_unit.of_iso e.some.symm
  exact h Z ((FusionCenter.invertible_iff _).mpr inv) e

end FusionCenter
end CatLib
