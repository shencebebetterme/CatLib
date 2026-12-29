/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:34:05 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.TwistDescent
public import CatLib.FusionCategory.Finiteness.BraidedComparison
public import CatLib.TensorCategory.Ribbon.BalancedScalar
import CatLib.FusionCategory.Witt.ProductRibbonDescent
import CatLib.TensorCategory.Ribbon.RibbonStructures
import CatLib.TensorCategory.Ribbon.Vafa.Torsion
import CatLib.TensorCategory.TwistScalar

/-! # Ribbon structures over a common braided form

Vafa's theorem places the twist of every simple object in the image
of the algebraically closed field of definition. The resulting
balancing descends and still respects duality, since the fusion rules
identify the dual of each label. This gives a bijection of ribbon
structures without assuming positivity or weak integrality.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]

/-- Dual-invariance of the twist on simple labels is the whole ribbon condition. -/
theorem BraidingTwist.isRibbon_iff_dual_scalar (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C] (b : BraidingTwist C) :
    b.IsRibbon ↔ ∀ i, balancedTwistScalar k b (fusionDualClass k i) = balancedTwistScalar k b i := by
  constructor
  · intro r i
    exact congrArg (fun z : kˣ => (z : k)) (Vafa.twistUnit_dual k ⟨b,r⟩ i)
  intro h
  apply PairBalancing.ribbon_of_simples (IsMultifusionCategory.semisimple (k:=k))
  intro i
  let : Simple (i.repᘁ) := simple_rightDual k i.rep
  change (b.θ.hom.app i.rep)ᘁ = b.θ.hom.app (i.repᘁ)
  rw [← balancedTwistScalar_smul_id k b i,← Vafa.Balanced.twist_of_simple k b]
  change rightAdjointMate _ = balancedTwistScalar k b (fusionDualClass k i) • 𝟙 _
  rw [h]
  exact TensorCategory.rightAdjointMate_smul_id k _ _

theorem RibbonStructure.eq_of_twistScalar {r s : RibbonStructure C}
    (h : ∀ i, twistScalar k r i = twistScalar k s i) : r = s := by
  apply RibbonStructure.ext_twist
  apply Iso.ext
  apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k:=k)) (𝟭 C) (𝟭 C)
  intro i
  rw [← twistScalar_smul_id k r,← twistScalar_smul_id k s,h]

namespace CommonBraidedForm

private theorem lift_torsion {K L : Type*} [Field K] [Field L] [IsAlgClosed K]
    (f : K →+* L) {x : L} (h : IsOfFinOrder x) :
    ∃ z : Kˣ, f (z : K) = x := by
  let := f.toAlgebra
  obtain ⟨n,p,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have t : IsIntegral K x := IsIntegral.of_pow p (by rw [e];exact isIntegral_one)
  obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=K)).2
    (⟨x,t⟩ : integralClosure K L)
  have a : f z = x := congrArg Subtype.val hz
  exact ⟨Units.mk0 z (fun u => h.isUnit.ne_zero (a.symm.trans (by rw [u,map_zero]))),a⟩

section
variable {k l : Type*} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
    {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory k C]
    [BraidedFusionCategory l D] (r : CommonBraidedForm k l C D)

/-- The corresponding twist scalars lift to a single scalar for each simple. -/
def MatchesRibbon (a : RibbonStructure C) (b : RibbonStructure D) : Prop :=
  ∀ i, ∃ z : r.K, r.left.field z = twistScalar k a i ∧
    r.right.field z = twistScalar l b (r.labels i)

theorem exists_left_ribbon (b : RibbonStructure D) :
    ∃ a : RibbonStructure C, r.MatchesRibbon a b := by
  let := SimpleClass.fintype l D
  choose t p using fun i => lift_torsion r.right.field
    (twistScalar_isOfFinOrder l b (r.labels i) (Vafa.simpleTwist_isOfFinOrder l b _))
  obtain ⟨s,h⟩ := r.descend_twist b t p
  have e (i) : balancedTwistScalar k s i = r.left.field (t i : r.K) :=
    smul_left_injective k (id_nonzero i.rep) ((balancedTwistScalar_smul_id k s i).trans (h i))
  have a : s.IsRibbon := by
    apply (BraidingTwist.isRibbon_iff_dual_scalar k s).mpr
    intro i
    rw [e,e]
    apply congrArg r.left.field
    apply r.right.field.injective
    rw [p,p,r.dual]
    exact congrArg (fun z : lˣ => (z : l)) (Vafa.twistUnit_dual l b _)
  exact ⟨⟨s,a⟩,fun i => ⟨_,(e i).symm,p i⟩⟩

theorem exists_right_ribbon (a : RibbonStructure C) :
    ∃ b : RibbonStructure D, r.MatchesRibbon a b := by
  obtain ⟨b,h⟩ := r.symm.exists_left_ribbon a
  refine ⟨b,fun i => ?_⟩
  obtain ⟨z,u,w⟩ := h (r.labels i)
  change r.left.field z = twistScalar k a (r.labels.symm (r.labels i)) at w
  rw [r.labels.symm_apply_apply] at w
  exact ⟨z,w,u⟩

variable {r} {a a' : RibbonStructure C} {b b' : RibbonStructure D}

omit [IsAlgClosed l] in
theorem MatchesRibbon.left_unique (h : r.MatchesRibbon a b) (g : r.MatchesRibbon a' b) :
    a = a' := by
  apply RibbonStructure.eq_of_twistScalar (k:=k)
  intro i
  obtain ⟨x,u,v⟩ := h i
  obtain ⟨y,p,q⟩ := g i
  exact u.symm.trans ((congrArg r.left.field (r.right.field.injective (v.trans q.symm))).trans p)

omit [IsAlgClosed k] in
theorem MatchesRibbon.right_unique (h : r.MatchesRibbon a b) (g : r.MatchesRibbon a b') :
    b = b' := by
  apply RibbonStructure.eq_of_twistScalar (k:=l)
  intro j
  obtain ⟨i,rfl⟩ := r.labels.surjective j
  obtain ⟨x,u,v⟩ := h i
  obtain ⟨y,p,q⟩ := g i
  exact v.symm.trans ((congrArg r.right.field (r.left.field.injective (u.trans p.symm))).trans q)

variable (r)

/-- The entire set of ribbon structures, before quotienting by equivalence. -/
def ribbonEquiv : RibbonStructure C ≃ RibbonStructure D where
  toFun a := (r.exists_right_ribbon a).choose
  invFun b := (r.exists_left_ribbon b).choose
  left_inv a := (r.exists_left_ribbon _).choose_spec.left_unique (r.exists_right_ribbon a).choose_spec
  right_inv b := (r.exists_right_ribbon _).choose_spec.right_unique (r.exists_left_ribbon b).choose_spec

theorem ribbonEquiv_spec (a : RibbonStructure C) : r.MatchesRibbon a (r.ribbonEquiv a) :=
  (r.exists_right_ribbon a).choose_spec

theorem ribbonEquiv_eq_iff : r.ribbonEquiv a = b ↔ r.MatchesRibbon a b :=
  ⟨fun e => e ▸ r.ribbonEquiv_spec a,fun h => (r.ribbonEquiv_spec a).right_unique h⟩

end
end CommonBraidedForm
end CatLib
