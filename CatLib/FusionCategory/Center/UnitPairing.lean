/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:09:15 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityScalars
public import CatLib.FusionCategory.Center.UnitMonodromy
public import CatLib.FusionCategory.Center.UnitLiftExact
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.CategoryTheory.Monoidal.Centralizer.ScalarMonodromy
public import CatLib.GroupTheory.PreMetricRadical

/-! # The self-braiding of a central lift and its change under twisting

Lifts of the unit form an isotropic subgroup. The polarization against a
lift of an invertible object evaluates the corresponding tensor automorphism
on the underlying object. Thus one can test membership in the radical
without calculating any half-braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace PointedBraiding
variable [BraidedCategory C] (h : HasScalarEnd k (𝟙_ C))

/-- Evaluate the polarization on arbitrary representatives. -/
theorem polarization_classOf {X Y : C} (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    ScalarMonodromy (polarization (self h) hx.classOf hy.classOf) X Y := by
  rw [polarization,self_mul,mul_div_cancel_left,monodromy_comm]
  have a : ScalarMonodromy (monodromy h hx.classOf hy.classOf)
      (rep hx.classOf) (rep hy.classOf) := monodromy_spec h _ _
  let e : X ≅ rep hx.classOf := (fromSkeletonToSkeletonIso _).symm
  let f : Y ≅ rep hy.classOf := (fromSkeletonToSkeletonIso _).symm
  exact ((a.of_mono_right f.hom).symm.of_mono_right e.hom).symm

end PointedBraiding

namespace FusionCenter
variable (h : HasScalarEnd k (𝟙_ (Center C)))

/-- The self-braiding is trivial on the kernel of the forgetful map. -/
theorem self_unitLifts (s : TensorIdentityAut C) : self h (unitLifts C s) = 1 := by
  let hx := s.isTensorInvertible_centralUnit
  let i : s.centralUnit ≅ rep (unitLifts C s) := (fromSkeletonToSkeletonIso _).symm
  apply Units.ext
  apply ((hx.tensor hx).hasScalarEnd h).smul_id_injective
  rw [Units.val_one,one_smul,← self_spec_of_iso h i,s.centralUnit_self]

theorem self_ker_forgetUnits (u : (Skeleton (Center C))ˣ) (hu : u ∈ (forgetUnits C).ker) :
    self h u = 1 := by
  obtain ⟨s,rfl⟩ := (unitLifts_exact C u).mp hu
  exact self_unitLifts h s

variable [unit : HasScalarEnd k (𝟙_ C)]

/-- The mixed pairing of a lift of the unit with any central invertible. -/
theorem polarization_unitLifts (s : TensorIdentityAut C) (u : (Skeleton (Center C))ˣ) :
    polarization (self h) (unitLifts C s) u = restrictUnits k s (forgetUnits C u) := by
  obtain ⟨Z,hz,rfl⟩ := IsTensorInvertible.exists_rep u
  rw [forgetUnits_classOf]
  let ht := hz.map (Center.forget C)
  have p := polarization_classOf h s.isTensorInvertible_centralUnit hz
  have e := (s.centralUnit_monodromy_iff Z _).mp p
  apply Units.ext
  apply (ht.hasScalarEnd unit).smul_id_injective
  exact e.symm.trans (s.restrictUnits_spec k ht)

/-- The values on any two lifts differ by character evaluation. -/
theorem self_mul_unitLifts (s : TensorIdentityAut C) (u : (Skeleton (Center C))ˣ) :
    self h (u * unitLifts C s) = self h u * restrictUnits k s (forgetUnits C u) := by
  rw [← polarization_unitLifts h s u,polarization,mul_comm (unitLifts C s),
    self_unitLifts,one_mul,mul_div_cancel]

variable [Finite (Skeleton (Center C))ˣ]

theorem unitLifts_mem_radical_iff (s : TensorIdentityAut C) :
    unitLifts C s ∈ (preMetricForm h).radical ↔
      (forgetUnits C).range ≤ (restrictUnits k s).ker := by
  rw [PreMetricForm.mem_radical]
  change (∀ u, polarization (self h) (unitLifts C s) u = 1) ↔ _
  simp only [polarization_unitLifts]
  exact ⟨fun he _ ⟨u,hu⟩ => hu ▸ he u, fun he u => he ⟨u,rfl⟩⟩

end FusionCenter
end CatLib
