/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:08:52 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedTwist

/-! # Balancing on the simple summands of a closed-alcove product

The hexagon is inherited by any summand of a product of interior lines.
One nonvanishing highest-weight coefficient of the pivot evaluation then
determines the scalar twist, including when the pivotal dimension is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k) {X : h.Modules}

private theorem scalar_evaluation {c : ℂ} (hc : h.balancing.θ.hom.app X = c • 𝟙 X)
    (x : X.obj.obj.obj.V) (φ : Module.Dual ℂ X.obj.obj.obj.V) :
    (show Module.Dual ℂ (Module.Dual ℂ X.obj.obj.obj.V) from
      (h.pivotal.iso.hom.app X).hom.hom.val.hom.hom x) φ =
      c * _root_.contractLeft ℂ X.obj.obj.obj.V
        ((β_ X (Xᘁ)).hom.hom.hom.val.hom.hom (x ⊗ₜ[ℂ] φ)) := by
  have p : h.pivotal.iso.hom.app X = c • (drinfeldIso X).hom := by
    change h.pivotal.iso.hom.app X ≫ (drinfeldIso X).inv = _ at hc
    rw [← Category.id_comp (drinfeldIso X).hom, ← Linear.smul_comp, ← hc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have d := congrArg (fun f : X ⊗ (Xᘁ) ⟶ 𝟙_ h.Modules => f.hom.hom) (drinfeldIso_evaluation X)
  change (drinfeldIso X).hom.hom.hom ▷ (X.obj.objᘁ : t.WeightModules k) ≫
    (ε_ (X.objᘁ : t.TypeOneModules k) ((X.objᘁ : t.TypeOneModules k)ᘁ)).hom =
      (β_ X (Xᘁ)).hom.hom.hom ≫ (ε_ X.obj (X.objᘁ)).hom at d
  erw [(TypeOne.closed (t.quantumDatum k)).evaluation,
    (TypeOne.closed (t.quantumDatum k)).evaluation] at d
  rw [p]
  change c * _ = _
  congr 1
  refine Eq.trans ?_ (congrArg (fun f : X.obj.obj ⊗ (X.obj.objᘁ) ⟶ 𝟙_ (t.WeightModules k) =>
    f.val.hom.hom (x ⊗ₜ[ℂ] φ)) d)
  change _ = _root_.contractLeft ℂ (Module.Dual ℂ X.obj.obj.obj.V)
    (TensorProduct.map (drinfeldIso X).hom.hom.hom.val.hom.hom
      (LinearMap.id : Module.End ℂ (X.obj.objᘁ).obj.V) (x ⊗ₜ[ℂ] φ))
  rw [TensorProduct.map_tmul]
  rfl

private theorem closed_scalar {c : ℂ} (hc : h.balancing.θ.hom.app X = c • 𝟙 X)
    (a : Weight t (k+1)) {x : X.obj.obj.obj.V} (hx : GradedHighest a.val X.obj.obj x) :
    c = closedTwist k a := by
  let U := X.obj.obj
  let := U.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ U.obj.V)
  obtain ⟨j,hj⟩ : ∃ j, U.p.basis.repr x j ≠ 0 := by
    by_contra! h
    exact hx.ne_zero (U.p.basis.repr.injective (by ext i; simp [h]))
  let φ := U.p.basis.dualBasis j
  have hs : ∀ l, U.p.dual.basis.repr φ l ≠ 0 → U.p.dual.degree l = -a.integralLabel := by
    rw [← show U.p.degree j = a.integralLabel from hx.support j hj]
    exact WeightModule.preserves (𝟙 (Uᘁ)) j
  have d := h.scalar_evaluation hc x φ
  rw [h.pivotal_component] at d
  change Module.evalEquiv ℂ U.obj.V (U.obj.ρ (t.pivot k).val x) φ =
    c * _root_.contractLeft ℂ U.obj.V
      (longestSwap X.obj.property (Xᘁ).obj.property (x ⊗ₜ[ℂ] φ)) at d
  rw [t.pivot_action k hx.weight, map_smul, LinearMap.smul_apply, Module.evalEquiv_apply,
    Module.Dual.eval_apply, longestSwap, LinearEquiv.trans_apply,
    a.longestFactors_highest_of_factorial a.closed_factorial hx X.obj.property (Xᘁ).obj.property] at d
  erw [t.cartanSwap_homogeneous k (X := U) (Y := Uᘁ) hx.support hs, map_smul,
    _root_.contractLeft_apply] at d
  change t.pivotPhase k a.integralLabel * φ x =
    c * (t.cartanPhase k a.integralLabel (-a.integralLabel) * φ x) at d
  rw [← mul_assoc] at d
  have q : φ x ≠ 0 := by simpa [φ, Basis.dualBasis_apply] using hj
  rw [closedTwist_eq_phases, mul_right_cancel₀ q d, mul_assoc,
    ← cartanPhase_add_right, neg_add_cancel, cartanPhase_zero_right, mul_one]

/-- Whenever a first-wall simple lies in the braided subcategory,
its scalar twist uses the same shifted level as the interior simples. -/
theorem closed_line_twist (hk : 1 ≤ k) (a : Weight t (k+1))
    (ha : h.cactus.good (a.closedModule hk)) :
    h.balancing.θ.hom.app ⟨a.closedModule hk,ha⟩ =
      closedTwist k a • 𝟙 (⟨a.closedModule hk,ha⟩ : h.Modules) := by
  let X : h.Modules := ⟨a.closedModule hk,ha⟩
  have := h.cactus.preservesLimits
  have : Simple (h.cactus.good.ι.obj X) := a.simple_closed hk
  have : Simple X := h.cactus.good.ι.simple_of_simple_obj X
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (X := X) (h.balancing.θ.hom.app X)
  exact hc.symm.trans (congrArg (fun z : ℂ => z • 𝟙 X)
    (h.closed_scalar hc.symm a (a.closedVector_highest hk)))

end CatLib.WZW.DynkinType.LongestAction
