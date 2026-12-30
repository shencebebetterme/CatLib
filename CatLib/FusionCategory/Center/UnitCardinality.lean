/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:48:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitReduction

/-! # The order of the central invertibles from the evaluation pairing

The pairing of tensor automorphisms with the kernel of conjugation
has equal left and right indices. If it separates automorphisms, the
number of central invertibles is a square times the order of the right
kernel. This applies to every field, including in positive characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory PointedBraiding TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasScalarEnd k (𝟙_ C)] [Finite (Skeleton (Center C))ˣ]
local notation "b" => unitRestriction k C

include k in
theorem finite_identityAut : Finite (TensorIdentityAut C) :=
  Finite.of_injective (unitLifts C) (unitLifts_injective k)

/-- The fixed inner classes and the induced characters account for
all invertible classes with trivial inner action. -/
theorem card_innerKernel :
    Nat.card (innerHom k C).ker = Nat.card (b).flip.ker * (b).ker.index := by
  let := finite_innerKernel k C
  let := finite_identityAut k C
  rw [bicharacter_kernel_index (b), Subgroup.card_mul_index]

/-- The order of the central invertibles when the evaluation pairing
separates automorphisms. -/
theorem card_central_units_of_injective (i : Function.Injective (b)) :
    Nat.card (Skeleton (Center C))ˣ =
      Nat.card (TensorIdentityAut C) ^ 2 * Nat.card (b).flip.ker := by
  rw [card_central_units_kernel k C, card_innerKernel k C,
    (MonoidHom.ker_eq_bot_iff (b)).mpr i, Subgroup.index_bot, pow_two]
  ac_rfl

variable {k C} (h : HasScalarEnd k (𝟙_ (Center C)))
local notation "K" => MonoidHom.ker (forgetUnits C)
local notation "q" => preMetricForm h

/-- The kernel of forgetting the half-braiding equals its orthogonal
if and only if the evaluation pairing separates the inner classes. -/
theorem perp_ker_forgetUnits_iff :
    (q).perp (K) = K ↔ Function.Injective (b).flip := by
  rw [injective_iff_map_eq_one]
  constructor
  · intro e x hx
    obtain ⟨u,rfl⟩ := forgetToInnerKernel_surjective k C x
    apply Subtype.ext
    exact e.le ((mem_perp_kernel_iff h u).mpr hx)
  · intro i
    refine le_antisymm ?_ (isotropic_ker_forgetUnits h).le_perp
    intro u hu
    exact congrArg Subtype.val (i _ ((mem_perp_kernel_iff h u).mp hu))

/-- Nondegeneracy together with self-orthogonality is equivalent to
nondegeneracy of the pairing on both sides. -/
theorem central_metric_and_perp_iff :
    (q).IsMetric ∧ (q).perp (K) = K ↔
      Function.Injective (b) ∧ Function.Injective (b).flip := by
  rw [← disjoint_radical_iff h, ← perp_ker_forgetUnits_iff h,
    (isotropic_ker_forgetUnits h).isMetric_iff,
    (isotropic_ker_forgetUnits h).reduction_isMetric_iff]
  exact ⟨fun ⟨⟨_,d⟩,e⟩ => ⟨d,e⟩, fun ⟨d,e⟩ =>
    ⟨⟨((q).radical_le_perp (K)).trans e.le,d⟩,e⟩⟩

/-- In the metric case the kernel equals its orthogonal precisely at
the lower bound for the order of the central invertibles. -/
theorem perp_ker_forgetUnits_iff_card (nd : (q).IsMetric) :
    (q).perp (K) = K ↔
      Nat.card (Skeleton (Center C))ˣ = Nat.card (TensorIdentityAut C) ^ 2 := by
  let := finite_identityAut k C
  have i := ((central_metric_iff_reduction h).mp nd).1
  rw [perp_ker_forgetUnits_iff h, ← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one,
    card_central_units_of_injective k C i]
  exact ⟨fun e => by rw [e,mul_one], fun e =>
    Nat.mul_left_cancel (pow_pos Nat.card_pos 2) (e.trans (mul_one _).symm)⟩

end CatLib.FusionCenter
