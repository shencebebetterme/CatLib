/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:54:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.CanonicalLagrangian
public import CatLib.FusionCategory.Center.UnitLiftExact
public import CatLib.FusionCategory.Pointed.InducedSupport

/-! # The invertible part of the canonical algebra

An invertible class maps to the canonical algebra with multiplicity
one exactly when it forgets to the tensor unit. This multiplicity
statement also holds when the center is not semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
local notation "L" => canonicalAlgebra k C

/-- This Hom dimension records the invertible part of the socle even
when the algebra is not semisimple as an object of the center. -/
theorem canonicalAlgebra_multiplicity (x : (Skeleton (Center C))ˣ) :
    Module.finrank k (rep x ⟶ (L).X) = if x ∈ (forgetUnits C).ker then 1 else 0 := by
  let F := Center.forget C
  let := FusionCategory.simpleUnit (C := C) k
  let := ((invertible x).map F).simple
  have e : x ∈ (forgetUnits C).ker ↔ Nonempty (F.obj (rep x) ≅ 𝟙_ C) :=
    Units.ext_iff.trans toSkeleton_eq_toSkeleton_iff
  exact (LinearAdjunction.finrank_hom_simple k (X := rep x) (Y := 𝟙_ C)
    (FusionCategory.centralInductionAdjunction k C)).trans (if_congr e.symm rfl rfl)

/-- The central invertibles occurring in the canonical algebra are precisely
the lifts of the unit, each indexed by a unique tensor automorphism. -/
theorem canonicalAlgebra_multiplicity_one_iff (x : (Skeleton (Center C))ˣ) :
    Module.finrank k (rep x ⟶ (L).X) = 1 ↔
      ∃! s : TensorIdentityAut C, unitLifts C s = x := by
  rw [canonicalAlgebra_multiplicity]
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  constructor
  · intro hx
    obtain ⟨s,rfl⟩ := (unitLifts_exact C x).mp hx
    exact ⟨s,rfl,fun t e => unitLifts_injective k e⟩
  · rintro ⟨s,rfl,_⟩
    exact forgetUnits_unitLifts s

/-- In a fusion center this kernel is the invertible support of the
canonical connected étale algebra. -/
theorem canonicalAlgebra_support [IsFusionCategory k (Center C)] :
    letI := FusionCategory.ofExisting k (Center C)
    (canonicalAlgebra_lagrangian_of_isFusion k C).1.invertibleSupport =
      (forgetUnits C).ker := by
  let := FusionCategory.ofExisting k (Center C)
  let := FusionCategory.simpleUnit (C := C) k
  exact IsConnectedEtaleAlgebraObject.invertibleSupport_inducedUnit
    (FusionCategory.centralInductionAdjunction k C)
    (canonicalAlgebra_lagrangian_of_isFusion k C).1 (Iso.refl _)

end CatLib.FusionCenter
