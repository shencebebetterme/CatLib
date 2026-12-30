/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:23:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.UnitDegrees
public import CatLib.FusionCategory.Center.UnitReduction
public import CatLib.GroupTheory.CharacterOrder
public import CatLib.FusionCategory.Grading.CenterOrder
public import CatLib.TensorCategory.Center.Finite

/-! # Detecting the central invertibles by universal degrees

For a universal grading the central unit lifts pair with a central
invertible through its degree in the abelianization. Thus the mixed
pairing separates lifts of the unit precisely when the quotient by
these degrees has trivial character group. The remaining test is the quadratic form on the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory TensorIdentityAut FusionCenter PointedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
  (γ : FusionGrading k C G)

/-- The abelianized degree of a class admitting a central lift. -/
def centralDegree : (innerHom k C).ker →* Abelianization G :=
  Abelianization.of.comp (γ.unitDegree.comp (innerHom k C).ker.subtype)

attribute [local instance] FusionCenter.centerRigid CentralEnd.finiteTensor

namespace IsUniversal
variable {γ} (h : γ.IsUniversal)

theorem unitRestriction_apply (s : TensorIdentityAut C) (x : (innerHom k C).ker) :
    unitRestriction k C s x = h.characterEquiv s (γ.unitDegree x.val) :=
  h.restrictUnits_apply s x.val

include h

theorem finite_abelianization : Finite (Abelianization G) := by
  let := fusionUniversalGradingGroup_finite k C
  let : Finite G := Finite.of_equiv _ h.equiv.toEquiv
  exact inferInstanceAs (Finite (G ⧸ commutator G))

/-- The obstruction to detecting a tensor automorphism by central
invertibles is the full character group of the cokernel of degree. -/
def unitRestrictionKernel :
    (unitRestriction k C).ker ≃* (Abelianization G ⧸ γ.centralDegree.range →* kˣ) :=
  characterPairingKernel h.characterEquiv (γ.unitDegree.comp (innerHom k C).ker.subtype)
    (unitRestriction k C) h.unitRestriction_apply

theorem unitRestriction_injective_iff_isPGroup
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Injective (unitRestriction k C) ↔
      IsPGroup p (Abelianization G ⧸ γ.centralDegree.range) := by
  let := h.finite_abelianization
  exact (character_pairing_injective_iff_trivial h.characterEquiv
    (γ.unitDegree.comp (innerHom k C).ker.subtype) (unitRestriction k C)
    h.unitRestriction_apply).trans (subsingleton_characters_iff_isPGroup k _)

/-- In positive characteristic the annihilator of the identity
automorphisms detects exactly the characteristic-primary degrees. -/
theorem unitRestriction_flip_ker_charP
    {p : ℕ} [Fact p.Prime] [CharP k p] (S : Sylow p (Abelianization G)) :
    (unitRestriction k C).flip.ker =
      (S : Subgroup (Abelianization G)).comap γ.centralDegree := by
  let := h.finite_abelianization
  exact character_pairing_right_kernel_charP k h.characterEquiv
    (γ.unitDegree.comp (innerHom k C).ker.subtype) (unitRestriction k C)
    h.unitRestriction_apply S

section Roots
variable [HasEnoughRootsOfUnity k (Monoid.exponent (Abelianization G))]

theorem unitRestriction_flip_ker : (unitRestriction k C).flip.ker = γ.centralDegree.ker := by
  let := h.finite_abelianization
  exact character_pairing_right_kernel h.characterEquiv
    (γ.unitDegree.comp (innerHom k C).ker.subtype) (unitRestriction k C) h.unitRestriction_apply

theorem unitRestriction_injective_iff :
    Function.Injective (unitRestriction k C) ↔ Function.Surjective γ.centralDegree := by
  let := h.finite_abelianization
  exact character_pairing_injective_iff h.characterEquiv
    (γ.unitDegree.comp (innerHom k C).ker.subtype) (unitRestriction k C) h.unitRestriction_apply

/-- Over an algebraically closed field of characteristic zero the
roots-of-unity hypothesis here holds automatically. -/
theorem metric_central_units_iff :
    letI := finiteUnits k (Center C)
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    (fusionForm k (Center C)).IsMetric ↔ Function.Surjective γ.centralDegree ∧
      (fixedInnerForm (hasScalarEnd_unit k (C := Center C))).IsMetric := by
  let := finiteUnits k (Center C)
  let := innerKernelCommGroup k C
  let := finite_innerKernel k C
  exact (central_metric_iff (hasScalarEnd_unit k (C := Center C))).trans
    (and_congr h.unitRestriction_injective_iff Iff.rfl)

end Roots

variable [IsFusionCategory k (Center C)]

theorem enough_abelian_roots :
    HasEnoughRootsOfUnity k (Monoid.exponent (Abelianization G)) := by
  let : Finite G := Finite.of_surjective γ.degree h.1
  exact enough_abelian_roots_of_card_ne_zero k G (γ.card_ne_zero_of_fusion_center h.1)

/-- A semisimple center implies the full grading criterion over the
given field, even in positive characteristic. -/
theorem metric_central_units_iff_of_fusion_center :
    letI := finiteUnits k (Center C)
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    (fusionForm k (Center C)).IsMetric ↔ Function.Surjective γ.centralDegree ∧
      (fixedInnerForm (hasScalarEnd_unit k (C := Center C))).IsMetric := by
  let := h.enough_abelian_roots
  exact h.metric_central_units_iff

end IsUniversal
end CatLib.FusionGrading
