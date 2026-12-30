/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:01:04 +08:00
-/
import CatLib.FusionCategory.Center.PointedForget
import CatLib.FusionCategory.Grading.SmallRank
import CatLib.Models.IzumiXu.Center.Splitting

/-! # Central lifts, universal grading characters and pointed factors -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section
variable (C : Type*) [Category* C] [MonoidalCategory C]

example : Function.MulExact (unitLifts C) (forgetUnits C) := unitLifts_exact C

example (X : C) (i : IsTensorInvertible X) :
    i.classOf ∈ (forgetUnits C).range ↔ Nonempty (HalfBraiding X) :=
  mem_forgetUnits_range_iff i

example (Z : Center C) : IsTensorInvertible Z ↔ IsTensorInvertible Z.1 :=
  invertible_iff Z

end

section
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
local notation "U" => semisimpleUniversalGradingGroup k C

example (u : (Skeleton (Center C))ˣ) :
    (U →* kˣ) ≃ {v // forgetUnits C v = forgetUnits C u} := characterFiber k C u

variable [CharZero k]

example : Nat.card (Skeleton (Center C))ˣ =
    Nat.card (Abelianization U) * Nat.card (forgetUnits C).range :=
  card_central_units k C

example (h : Nat.card (SimpleClass C) < 60) :
    Function.Injective (forgetUnits C) ↔ Subsingleton (U) :=
  forgetUnits_injective_iff_of_rank_lt_sixty k C h

end

section
open CatLib.IzumiXu CatLib.ClosedSimpleClasses CatLib.DeligneTensorProduct
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
  Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory productBraiding
variable (s : Branch) (σ : ℂ ≃+* ℂ)
local notation "V" => Galois.Space s σ
local notation "Z" => Center V
local notation "P" => invertibles ℂ (Z)

local instance : BraidedFusionCategory ℂ (Z) := BraidedFusionCategory.ofExisting ℂ _
local instance : Fintype (SimpleClass (Z)) := SimpleClass.fintype ℂ _

example : LinearBraidedEquivalence ℂ
    (FusionProduct ℂ (P).Category (P).centralizer.Category) (Z) :=
  Double.splitting s σ

example : TensorCategory.globalDim ℂ (P).centralizer.Category =
    TensorCategory.globalDim ℂ (V) ^ 2 / 3 :=
  Double.complement_intrinsicDim s σ

end
