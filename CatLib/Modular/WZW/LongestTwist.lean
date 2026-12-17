/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:26:23 +08:00
-/
module

public import CatLib.Modular.WZW.LongestHexagon
public import CatLib.Modular.WZW.HighestTwist
public import CatLib.TensorCategory.Pivotal.FullSubcategory

/-! # Conformal twists for the longest-word crossing

The braided subcategory of the type-one category inherits its spherical
structure from graded representations. On a highest vector the root factors
of the crossing disappear. Evaluating the Cartan part against a dual vector
then identifies the twist on each alcove simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

/-- The braided tensor category on which the longest-word crossing satisfies
both hexagons. -/
abbrev Modules := h.cactus.good.FullSubcategory

abbrev tensorCategory : TensorCategory ℂ h.Modules := h.cactus.tensorCategory ℂ

/-- Restriction of the quantum group pivot to the braided category. -/
def pivotal : PivotalStructure h.Modules := (t.typeOnePivotal k).restrict h.cactus.good.ι

theorem traceSpherical : h.pivotal.IsTraceSpherical :=
  (t.typeOneTraceSpherical k).restrict h.cactus.good.ι

abbrev sphericalCategory : SphericalCategory h.Modules where
  pivotal := h.pivotal
  traceSpherical := h.traceSpherical

abbrev balancing : BraidingTwist h.Modules := pivotalBraidingTwist h.pivotal

theorem pivotal_component (X : h.Modules) :
    (h.pivotal.iso.hom.app X).hom.hom = (t.weightPivotal k).iso.hom.app X.obj.obj := by
  unfold pivotal
  rw [h.cactus.pivotal_component]
  exact (TypeOne.closed (t.quantumDatum k)).pivotal_component (t.weightPivotal k) X.obj

theorem trace {X : h.Modules} (f : X ⟶ X) :
    (h.pivotal.leftTrace f).hom.hom = (t.weightPivotal k).leftTrace f.hom.hom := by
  unfold pivotal
  rw [h.cactus.pivotal_trace, t.typeOneTrace]

theorem trace_basis {X : h.Modules} [Fintype X.obj.obj.Index] (f : X ⟶ X) :
    (h.pivotal.leftTrace f).hom.hom.val.hom.hom (1 : ℂ) =
      ∑ i, t.pivotPhase k (X.obj.obj.p.degree i) *
        X.obj.obj.p.basis.repr (f.hom.hom.val.hom.hom (X.obj.obj.p.basis i)) i := by
  rw [h.trace]
  exact t.weightPivotalTrace k f.hom.hom

theorem dim_eq_qdim {X : h.Modules} [Fintype X.obj.obj.Index] (a : Weight t k)
    (hw : t.HasWeylCharacter k X.obj.obj.p a) :
    (h.pivotal.dim X).asHom.hom.hom.val.hom.hom (1 : ℂ) = (a.qdim : ℂ) := by
  change (h.pivotal.leftTrace (𝟙 X)).hom.hom.val.hom.hom (1 : ℂ) = _
  rw [h.trace]
  exact t.weightPivotalDim_eq_qdim k (X := X.obj.obj) a hw

/-- The labelled simple in the braided category. -/
def line (a : Weight t k) : h.Modules := ⟨a.integrableModule, h.good a⟩

instance simple_line (a : Weight t k) : Simple (h.line a) := by
  have := h.cactus.preservesLimits
  have : Simple (h.cactus.good.ι.obj (h.line a)) := a.simple_integrableModule
  exact h.cactus.good.ι.simple_of_simple_obj _

theorem line_iso_iff (a b : Weight t k) : Nonempty (h.line a ≅ h.line b) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact (a.integrableModule_iso_iff b).mp ⟨h.cactus.good.ι.mapIso e⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

def labels : Weight t k ↪ SimpleClass h.Modules where
  toFun a := SimpleClass.of (h.line a)
  inj' a b e := (h.line_iso_iff a b).mp (SimpleClass.of_eq_iff.mp e)

variable {X : h.Modules} {a : Weight t k} {x : X.obj.obj.obj.V}

/-- The root factors fix a tensor beginning with a highest vector. -/
theorem braiding_highest (hx : GradedHighest a.val X.obj.obj x) (Y : h.Modules)
    (y : Y.obj.obj.obj.V) :
    (β_ X Y).hom.hom.hom.val.hom.hom (x ⊗ₜ[ℂ] y) =
      t.cartanSwap k X.obj.obj Y.obj.obj (x ⊗ₜ[ℂ] y) := by
  change longestSwap X.obj.property Y.obj.property (x ⊗ₜ[ℂ] y) = _
  rw [longestSwap, LinearEquiv.trans_apply,
    a.longestFactors_highest hx X.obj.property Y.obj.property]

private theorem drinfeld_eval (x : X.obj.obj.obj.V) (φ : Module.Dual ℂ X.obj.obj.obj.V) :
    (show Module.Dual ℂ (Module.Dual ℂ X.obj.obj.obj.V) from
      (drinfeldIso X).hom.hom.hom.val.hom.hom x) φ =
      _root_.contractLeft ℂ X.obj.obj.obj.V
        ((β_ X (Xᘁ)).hom.hom.hom.val.hom.hom (x ⊗ₜ[ℂ] φ)) := by
  have d := congrArg (fun f : X ⊗ (Xᘁ) ⟶ 𝟙_ h.Modules => f.hom.hom) (drinfeldIso_evaluation X)
  change (drinfeldIso X).hom.hom.hom ▷ (X.obj.objᘁ : t.WeightModules k) ≫
    (ε_ (X.objᘁ : t.TypeOneModules k) ((X.objᘁ : t.TypeOneModules k)ᘁ)).hom =
      (β_ X (Xᘁ)).hom.hom.hom ≫ (ε_ X.obj (X.objᘁ)).hom at d
  erw [(TypeOne.closed (t.quantumDatum k)).evaluation,
    (TypeOne.closed (t.quantumDatum k)).evaluation] at d
  refine Eq.trans ?_ (congrArg (fun f : X.obj.obj ⊗ (X.obj.objᘁ) ⟶ 𝟙_ (t.WeightModules k) =>
    f.val.hom.hom (x ⊗ₜ[ℂ] φ)) d)
  change _ = _root_.contractLeft ℂ (Module.Dual ℂ X.obj.obj.obj.V)
    (TensorProduct.map (drinfeldIso X).hom.hom.hom.val.hom.hom
      (LinearMap.id : Module.End ℂ (X.obj.objᘁ).obj.V) (x ⊗ₜ[ℂ] φ))
  rw [TensorProduct.map_tmul]
  rfl

theorem drinfeld_highest (hx : GradedHighest a.val X.obj.obj x)
    (φ : Module.Dual ℂ X.obj.obj.obj.V) :
    (show Module.Dual ℂ (Module.Dual ℂ X.obj.obj.obj.V) from
      (drinfeldIso X).hom.hom.hom.val.hom.hom x) φ =
      t.cartanPhase k a.integralLabel (-a.integralLabel) * φ x := by
  refine (h.drinfeld_eval (X := X) x φ).trans ?_
  exact (congrArg (_root_.contractLeft ℂ X.obj.obj.obj.V)
    (h.braiding_highest (X := X) hx (Xᘁ) φ)).trans (contract_cartan hx φ)

private theorem pivot_highest (hx : GradedHighest a.val X.obj.obj x) :
    (h.pivotal.iso.hom.app X).hom.hom.val.hom.hom x =
      (drinfeldIso X).hom.hom.hom.val.hom.hom (a.twist • x) := by
  rw [h.pivotal_component]
  change Module.evalEquiv ℂ X.obj.obj.obj.V (X.obj.obj.obj.ρ (t.pivot k).val x) =
    (show Module.Dual ℂ (Module.Dual ℂ X.obj.obj.obj.V) from
      (drinfeldIso X).hom.hom.hom.val.hom.hom (a.twist • x))
  rw [t.pivot_action k hx.weight, map_smul, map_smul]
  apply LinearMap.ext
  intro φ
  erw [LinearMap.smul_apply, LinearMap.smul_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
    h.drinfeld_highest (X := X) hx φ, smul_eq_mul, smul_eq_mul, a.twist_eq_phases]
  rw [mul_assoc, ← mul_assoc (t.cartanPhase _ _ _), ← cartanPhase_add_right,
    add_neg_cancel, cartanPhase_zero_right, one_mul]

set_option maxRecDepth 3000 in
/-- The twist acts by the conformal phase on every highest vector. -/
theorem balancing_highest (hx : GradedHighest a.val X.obj.obj x) :
    (h.balancing.θ.hom.app X).hom.hom.val.hom.hom x = a.twist • x := by
  change (drinfeldIso X).inv.hom.hom.val.hom.hom
    ((h.pivotal.iso.hom.app X).hom.hom.val.hom.hom x) = _
  rw [h.pivot_highest (X := X) hx]
  exact congrArg (fun f : X ⟶ X => f.hom.hom.val.hom.hom (a.twist • x))
    (drinfeldIso X).hom_inv_id

/-- The cyclicity of the highest vector determines the balancing on the entire simple. -/
theorem line_twist (a : Weight t k) :
    h.balancing.θ.hom.app (h.line a) = a.twist • 𝟙 (h.line a) := by
  apply h.cactus.good.ι.map_injective
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  exact WeightModule.hom_ext_of_cyclic _ _ a.alcoveVector_cyclic
    (h.balancing_highest (X := h.line a) a.alcoveVector_highest)

end CatLib.WZW.DynkinType.LongestAction
