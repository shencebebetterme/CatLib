/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:23:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.UnitDegrees
public import CatLib.FusionCategory.Center.UnitReduction
public import CatLib.GroupTheory.CharacterRestriction
public import CatLib.TensorCategory.Center.Finite

/-! # Detecting the central invertibles by universal degrees

For a universal grading the central unit lifts pair with a central
invertible through its degree in the abelianization. Thus the mixed
pairing separates lifts of the unit precisely when these degrees fill the
abelianization. The remaining test is the quadratic form on the kernel.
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

attribute [local instance] FusionCenter.centerRigid CentralEnd.finiteTensor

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

end IsUniversal
end CatLib.FusionGrading
