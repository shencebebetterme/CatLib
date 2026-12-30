/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:19:17 +08:00
-/
module

public import CatLib.Modular.ActionLift
public import CatLib.TensorCategory.Extension.ThirdPullback

/-! # A common obstruction group for a modular-data action

The coefficient action is already determined by the permutations whenever
the individual permutations lift. The obstruction of each multiplicative
lift is the pullback of one universal class. Lifts conjugate by an element
of the simple kernel give equal obstructions in the same group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
universe u v

namespace BraidedAutEquivClass

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C]

/-- On a split semisimple category, the permutation of simple objects
determines conjugation on tensor automorphisms of the identity. -/
theorem coefficientAction_eq_of_labels (a b : BraidedAutEquivClass k C)
    (h : a.simplePerm = b.simplePerm) : coefficientAction k C a = coefficientAction k C b := by
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro E F e
  let i := SimpleClass.isoOfLabels (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) E.equiv F.equiv e
  exact MulEquiv.ext (TensorIdentityAut.transport_congr E.equiv i)

theorem simpleKernel_le_coefficients :
    simpleKernel k C ≤ (coefficientAction k C).ker := by
  intro a h
  refine MonoidHom.mem_ker.mpr ((coefficientAction_eq_of_labels a 1 ?_).trans (map_one _))
  exact Equiv.ext fun i => ((mem_simpleKernel a).mp h i).trans
    (one_smul (BraidedAutEquivClass k C) i).symm

end BraidedAutEquivClass

namespace ModularDataEquiv
open BraidedAutEquivClass

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {r : RibbonStructure C}

theorem ker_le_coefficients (r : RibbonStructure C) :
    (r.autoToData k).ker ≤ ((BraidedAutEquivClass.coefficientAction k C).comp
      (r.autoSubgroup k).subtype).ker :=
  fun a h => simpleKernel_le_coefficients ((mem_simpleKernel a.val).mpr
    ((r.mem_ker_autoToData a).mp h))

section
variable {G : Type*} [Group G] {ρ : G →* ModularDataEquiv k r r} (h : Pointwise ρ)

/-- This action is defined even when no homomorphism of lift classes exists. -/
def labelCoefficients : G →* MulAut (TensorIdentityAut C) :=
  HomLift.descend ((pointwise_iff ρ).mp h) _ (ker_le_coefficients r)

theorem labelCoefficients_apply (g : G) (a : r.autoSubgroup k) (ha : r.autoToData k a = ρ g) :
    labelCoefficients h g = BraidedAutEquivClass.coefficientAction k C a.val :=
  HomLift.descend_apply ((pointwise_iff ρ).mp h) _ (ker_le_coefficients r) g a ha

theorem coefficients_eq (τ : ClassLift ρ) :
    coefficients (braidedClasses τ) = labelCoefficients h :=
  DFunLike.ext _ _ fun g => (labelCoefficients_apply h g (τ.val g)
    (DFunLike.congr_fun τ.property g)).symm

end

variable {G : Type (max u v)} [Group G] {ρ : G →* ModularDataEquiv k r r} (h : Pointwise ρ)

/-- A pullback in the coefficient group determined by the label action. -/
def actionObstruction₃ (τ : ClassLift ρ) :
    groupCohomology (twistedCoefficients (labelCoefficients h)) 3 :=
  twistedPullback (braidedClasses τ) (coefficients_eq h τ) 3 (thirdKInvariant k C)

theorem actionObstruction₃_eq_zero_iff (τ : ClassLift ρ) :
    actionObstruction₃ h τ = 0 ↔ Nonempty (Lift (braidedClasses τ)) := by
  suffices ∀ (σ : G →* MulAut (TensorIdentityAut C)) (p : coefficients (braidedClasses τ) = σ),
      twistedPullback (braidedClasses τ) p 3 (thirdKInvariant k C) = 0 ↔
        Nonempty (Lift (braidedClasses τ)) from this _ (coefficients_eq h τ)
  intro σ p
  subst σ
  rw [← obstruction₃_eq_zero_iff_lift, obstruction₃_eq_pullback]

/-- Simultaneous conjugation by a label-fixing autoequivalence leaves
the obstruction unchanged, including its coefficient action. -/
theorem actionObstruction₃_conjugate (a : (r.autoToData k).ker) (τ : ClassLift ρ) :
    actionObstruction₃ h (a • τ) = actionObstruction₃ h τ := by
  symm
  unfold actionObstruction₃
  apply DFunLike.congr_fun (twistedPullback_congr _ _ _ _ a.val.val
    (MonoidHom.mem_ker.mp (ker_le_coefficients r a.property)) ?_)
  intro g
  change a.val.val * (τ.val g).val * a.val.val⁻¹ * a.val.val =
    a.val.val * (τ.val g).val
  rw [mul_assoc,inv_mul_cancel,mul_one]

/-- Different splittings need not be tested separately when they are
conjugate by the kernel. -/
def obstructionMap : HomLift.Classes (r.autoToData k) ρ →
    groupCohomology (twistedCoefficients (labelCoefficients h)) 3 :=
  Quotient.lift (actionObstruction₃ h) (by
    rintro _ τ ⟨a,rfl⟩
    exact actionObstruction₃_conjugate h a τ)

theorem actionLifts_iff_zero_mem : ActionLifts ρ ↔ 0 ∈ Set.range (obstructionMap h) := by
  rw [actionLifts_iff_classLift]
  constructor
  · rintro ⟨τ,z⟩
    exact ⟨Quotient.mk _ τ,(actionObstruction₃_eq_zero_iff h τ).mpr z⟩
  · rintro ⟨x,z⟩
    revert z
    exact Quotient.inductionOn x fun τ z => ⟨τ,(actionObstruction₃_eq_zero_iff h τ).mp z⟩

/-- Once a multiplicative base lift is known, the search domain is
nonabelian first cohomology for its conjugation action. -/
theorem actionLifts_iff_h1 (τ : ClassLift ρ) :
    ActionLifts ρ ↔ ∃ z : NonabelianH1.Classes (HomLift.action τ),
      obstructionMap (pointwise_of_classLift τ) (HomLift.classEquiv τ z) = 0 := by
  rw [actionLifts_iff_zero_mem (pointwise_of_classLift τ)]
  exact (HomLift.classEquiv τ).exists_congr_right.symm

end ModularDataEquiv
end CatLib
