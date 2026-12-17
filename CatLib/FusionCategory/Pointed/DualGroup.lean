/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:18:25 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DualExtension
public import CatLib.FusionCategory.Pointed.GroupRingAssociator

/-! # The crossed product and based group ring of a pointed dual -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra Subgroup
open GroupTheoreticalCategory ExtensionH2
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P : SubgroupDatum h)
local notation "T" => TwistedGradedVec ω h
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "N" => normalizer (P.H : Set G)
local notation "π" => QuotientGroup.mk' (P.H.subgroupOf (normalizer P.H))
variable [IsAlgClosed k] [CharZero k]
local notation "U" => (Skeleton D)ˣ
local notation "B" => normalizerHom (hω := h) (hψ := P.law)

namespace Admissible
variable {P} (s : P.Admissible)

/-- The crossed product of the characters of H with G/H, using the
factor set of a section of the invertible bimodule extension. -/
abbrev dualGroup : Type u :=
  letI := s.normal
  Crossed (factor_cocycle (hasQuotientAction s.extension) s.extension.surjInvRightHom)

def dualGroupEquiv : s.dualGroup ≃* (U) :=
  letI := s.normal
  (crossedEquiv s.extension s.extension.surjInvRightHom).toMulEquiv

def labels : s.dualGroup ≃ SimpleClass (D) :=
  letI : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  s.dualGroupEquiv.toEquiv.trans (simpleClassEquivTensorUnits (P.pointed_dual_iff.mpr s)).symm

theorem degree (a : s.dualGroup) :
    toSkeleton (s.labels a).rep = (s.dualGroupEquiv a : Skeleton (D)) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let e := simpleClassEquivTensorUnits (P.pointed_dual_iff.mpr s)
  exact congrArg Units.val (e.apply_symm_apply (s.dualGroupEquiv a))

instance : Finite s.dualGroup := by
  let := SimpleClass.fintype k (D)
  exact Finite.of_equiv _ s.labels.symm

/-- Naidu 4.5, including the bijection of bases. -/
def dualCategorification : Categorification (groupRingBased s.dualGroup) k (D) := by
  refine (Categorification.groupRingEquiv k s.dualGroup (D)).symm ?_
  refine ⟨s.labels,?_,fun a b => ?_⟩
  · apply toSkeleton_eq_toSkeleton_iff.mp
    rw [degree,map_one]
    rfl
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [Skeleton.toSkeleton_tensorObj,degree,degree,degree,map_mul]
  rfl

def dualGrothendieckRing : MonoidAlgebra ℤ s.dualGroup ≃+* GrothendieckRing (D) :=
  s.dualCategorification.ringEquiv

/-- The ratio of the two triple-product maps on the chosen bimodule representatives. -/
def dualAssociator : s.dualGroup → s.dualGroup → s.dualGroup → kˣ :=
  s.dualCategorification.productScalar

theorem dualAssociator_cocycle : IsAssociatorCocycle s.dualAssociator :=
  s.dualCategorification.productScalar_cocycle

/-- Naidu 4.9 with the degree labels fixed by the extension. -/
theorem dual_equivalence :
    ∃ E : TwistedGradedVec s.dualAssociator s.dualAssociator_cocycle ≌ D,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
        ∀ a, Nonempty (E.functor.obj (GradedVec.line k a) ≅ (s.labels a).rep) :=
  s.dualCategorification.productScalar_equivalence

end Admissible
end CatLib.TwistedGradedVec.SubgroupDatum
