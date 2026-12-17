/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:37:40 +08:00
-/
module

public import CatLib.Modular.WZW.MonodromyTop
public import CatLib.Modular.WZW.PivotalPartial
public import CatLib.Modular.WZW.LongestRibbon

/-! # Hopf links for the longest-word crossing

Closing the second strand on a tensor with highest first vector gives
the weight character evaluated at the shifted first label. The partial
trace is a graded intertwiner, so its value on this cyclic vector determines
the whole endomorphism. Closing the remaining strand contributes the
pivotal dimension and recovers the normalized Kac–Peterson ratio.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig FusionCenter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {t : DynkinType} {k : ℕ} {X Y : t.WeightModules k}
local notation "p" => t.weightPivotal k

/-- The positive Hopf loop acts on a highest vector by the weight sum. -/
theorem partial_monodromy_probe {ℓ : ℕ} [Fintype Y.Index]
    (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
    (f : X ⊗ Y ⟶ X ⊗ Y)
    (hf : ∀ z : X.obj.V ⊗[ℂ] Y.obj.V, f.val.hom.hom z = longestMonodromy hX hY z)
    (a : Weight t ℓ)
    (hm : ∀ i, t.height (X.p.degree i) ≤ t.height a.degree)
    {x : X.obj.V} (hx : X.p.proj a.degree x = x) :
    (pivotalPartialRight (p) f).val.hom.hom x =
      (∑ i, t.probePhase k a.val (t.dynkinCoordinates.symm (Y.p.degree i))) • x := by
  let g := pivotalPartialRight (p) f
  have hg : X.p.proj a.degree (g.val.hom.hom x) = g.val.hom.hom x := by
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm g a.degree)) x
    change X.p.proj a.degree (g.val.hom.hom x) = g.val.hom.hom (X.p.proj a.degree x) at e
    rw [hx] at e
    exact e
  rw [Finset.sum_smul]
  refine hg.symm.trans ?_
  unfold g
  rw [partial_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy : Y.p.proj (Y.p.degree i) (Y.p.basis i) = Y.p.basis i := by simp
  rw [Partial.close_map, hf, Weight.proj_monodromy_of_maximal hX hY a hm hx hy, Partial.close_smul,
    Partial.close_tmul]
  erw [pivotalCap_basis (Y := Y) i, smul_smul, a.probePhase_eq_pivot_cartan]

/-- The positive Hopf loop acts on a highest vector by the weight sum. -/
theorem partial_monodromy_sum [Simple X] [Fintype Y.Index]
    (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
    (f : X ⊗ Y ⟶ X ⊗ Y)
    (hf : ∀ z : X.obj.V ⊗[ℂ] Y.obj.V, f.val.hom.hom z = longestMonodromy hX hY z)
    (a : Weight t k) {x : X.obj.V} (hx : GradedHighest a.val X x) :
    (pivotalPartialRight (p) f).val.hom.hom x =
      (∑ i, t.phase k a (t.dynkinCoordinates.symm (Y.p.degree i))) • x :=
  partial_monodromy_probe hX hY f hf a (a.basis_height_le a.coord_factorial_ne_zero hx) hx.proj

/-- The positive Hopf loop acts on a highest vector by the normalized character. -/
theorem partial_monodromy_highest [Simple X] [Fintype Y.Index]
    (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
    (f : X ⊗ Y ⟶ X ⊗ Y)
    (hf : ∀ z : X.obj.V ⊗[ℂ] Y.obj.V, f.val.hom.hom z = longestMonodromy hX hY z)
    (a b : Weight t k) {x : X.obj.V} (hx : GradedHighest a.val X x)
    (hb : t.HasWeylCharacter k Y.p b) :
    (pivotalPartialRight (p) f).val.hom.hom x = t.character k b.val a • x := by
  rw [← t.character_of_weights k Y.p b hb a]
  exact partial_monodromy_sum hX hY f hf a hx

theorem trace_of_partial_scalar [Fintype X.Index] (f : X ⊗ Y ⟶ X ⊗ Y) (c : ℂ)
    (hg : pivotalPartialRight (p) f = c • 𝟙 X) :
    ((p).leftTrace f).val.hom.hom (1 : ℂ) =
      (∑ i, t.pivotPhase k (X.p.degree i)) * c := by
  have he : (p).leftTrace f = (p).leftTrace (pivotalPartialRight (p) f) :=
    congrArg End.asHom (trace_partial_right (p) f)
  rw [he, hg, t.weightPivotalTrace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * X.p.basis.repr (c • X.p.basis i) i = _
  simp

theorem trace_monodromy [Simple X] [Fintype X.Index] [Fintype Y.Index]
    (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
    (f : X ⊗ Y ⟶ X ⊗ Y)
    (hf : ∀ z : X.obj.V ⊗[ℂ] Y.obj.V, f.val.hom.hom z = longestMonodromy hX hY z)
    (a b : Weight t k) {x : X.obj.V} (hx : GradedHighest a.val X x)
    (hcyc : ∀ u : X.obj.V, ∃ g, X.obj.ρ g x = u)
    (ha : t.HasWeylCharacter k X.p a) (hb : t.HasWeylCharacter k Y.p b) :
    ((p).leftTrace f).val.hom.hom (1 : ℂ) =
      t.normalizedS k a b / t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) := by
  have hg : pivotalPartialRight (p) f = t.character k b.val a • 𝟙 X := by
    apply WeightModule.hom_ext_of_cyclic _ _ hcyc
    exact partial_monodromy_highest hX hY f hf a b hx hb
  rw [trace_of_partial_scalar f _ hg, ← t.weightPivotalDim k X,
    t.weightPivotalDim_eq_qdim k (X := X) a ha,
    t.character_alcove, ← t.normalizedS_qdim, t.normalizedS_symmetric k b a,
    t.normalizedS_symmetric k a (Weight.vacuum t k)]
  field_simp [t.normalizedS_vacuum_ne_zero k a, t.normalizedS_vacuum_ne_zero k (Weight.vacuum t k)]

namespace LongestAction
variable (h : t.LongestAction k)

/-- Evaluation of the Hopf link of two labelled alcove lines. -/
theorem hopfLink (a b : Weight t k) (ha : a.HasAlcoveCharacter) (hb : b.HasAlcoveCharacter) :
    (h.pivotal.leftTrace (doubleBraiding (h.line a) (h.line b)).hom).hom.hom.val.hom.hom (1 : ℂ) =
      t.normalizedS k a b / t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) := by
  let := a.alcoveFintype
  let := b.alcoveFintype
  rw [h.trace]
  exact trace_monodromy a.alcoveModule_integral b.alcoveModule_integral
    (doubleBraiding (h.line a) (h.line b)).hom.hom.hom (fun _ => rfl)
    a b a.alcoveVector_highest a.alcoveVector_cyclic ha hb

end LongestAction
end CatLib.WZW.DynkinType
