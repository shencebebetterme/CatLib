/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:45:21 +08:00
-/
module

public import CatLib.Modular.WZW.TiltingHighest
public import CatLib.Modular.WZW.AdjointResolution
public import CatLib.Modular.WZW.ProbeRotation
public import CatLib.NumberTheory.PrimitiveAutomorphism

/-! # Specializing the dimension character at roots of the same squared order

The module is constructed at the standard parameter. Its integral weight
character can be evaluated at any complex root whose square has the same
order. Changing the sign of the root multiplies this evaluation by a single
sign on an indecomposable module, since simple roots have even height.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {t : DynkinType} {k : ℕ} (X : t.TypeOneModules k)

/-- The integral weight character evaluated on the pivot at `z`. -/
def pivotCharacter (z : ℂ) : ℂ :=
  let := X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)
  ∑ i, z ^ t.height (X.obj.p.degree i)

theorem pivotCharacter_standard :
    pivotCharacter X (t.q k) = t.probeValue k X 0 := by
  let := X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)
  rw [probeValue_zero_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← t.weight_pivotWord,weight_eq]
  rfl

theorem pivotCharacter_neg (d : Indecomposable X) (i : X.obj.Index) (z : ℂ) :
    pivotCharacter X (-z) =
      (-1 : ℂ) ^ t.height (X.obj.p.degree i) * pivotCharacter X z := by
  have hf (b : Fin t.rank → ℤ) (l : Fin t.rank) :
      (-1 : ℂ) ^ t.height (b + t.cartan l) = (-1 : ℂ) ^ t.height b := by
    rw [map_add,t.height_simple,zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),mul_comm (t.d l : ℤ),
      zpow_mul,show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,one_zpow,mul_one]
  unfold pivotCharacter
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_one_mul z,mul_zpow]
  exact congrArg (· * z ^ t.height (X.obj.p.degree j))
    (t.degree_invariant_of_indecomposable k X d (fun b => (-1 : ℂ) ^ t.height b) hf i j)

theorem pivotCharacter_zero_iff (d : Indecomposable X) {z : ℂ}
    (hz : orderOf (z ^ 2) = t.lacing * (k + t.dualCoxeter)) :
    pivotCharacter X z = 0 ↔ t.probeValue k X 0 = 0 := by
  let n := t.lacing * (k + t.dualCoxeter)
  have : NeZero n := ⟨(Nat.mul_pos t.lacing_pos (Nat.add_pos_right k t.dualCoxeter_pos)).ne'⟩
  have hp : IsPrimitiveRoot ((t.q k : ℂ) ^ 2) n := by
    rw [show n = _ from (t.orderOf_q_sq k).symm]
    exact IsPrimitiveRoot.orderOf _
  have hq : IsPrimitiveRoot (z ^ 2) n := by
    rw [show n = _ from hz.symm]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨σ,hσ⟩ := hp.exists_aut hq
  have he : σ (t.probeValue k X 0) = pivotCharacter X (σ (t.q k)) := by
    rw [← pivotCharacter_standard]
    unfold pivotCharacter
    simp only [map_sum,map_zpow₀]
  conv_rhs => rw [← map_eq_zero_iff σ σ.injective,he]
  rw [map_pow,sq_eq_sq_iff_eq_or_eq_neg] at hσ
  rcases hσ with e | e
  · rw [e]
  obtain ⟨i,_⟩ := exists_max_height X d.1
  rw [e,pivotCharacter_neg X d i,mul_eq_zero,or_iff_right (zpow_ne_zero _ (by norm_num))]

namespace LongestAction
variable {h : t.LongestAction k} {Y : h.AlcoveTensors}

/-- The dimension test for the integral character at every complex root
with the prescribed squared order, including the odd order lift. -/
theorem alcoveTensor_pivotCharacter_ne_zero_iff (d : Indecomposable Y.obj.obj.obj)
    {z : ℂ} (hz : orderOf (z ^ 2) = t.lacing * (k + t.dualCoxeter)) :
    pivotCharacter Y.obj.obj.obj z ≠ 0 ↔ LevelBound Y.obj.obj.obj := by
  have := h.ambientTensorCategory
  rw [ne_eq,pivotCharacter_zero_iff _ d hz,← h.projected_zero_iff_probe Y.obj d,
    h.ambientCyclicTrace.isZero_project_iff (h.indecomposable_ambient d),
    ← alcoveTensor_dim_ne_zero_iff d,ne_eq,← h.alcoveClosure.ι.map_eq_zero_iff]
  rfl

/-- Choose a single highest summand for all evaluations. The strict upper
wall is written in terms of the order of the squared parameter and the
shifted weight. At or above the wall, both closures of every endomorphism
vanish in the original ribbon category. -/
theorem exists_indecomposable_at_order (h : t.LongestAction k) (a : Fin t.rank → ℕ)
    (ha : ∀ i, a i ≠ 0 → t.comark i ≤ k) :
    ∃ Y : h.AlcoveTensors, Indecomposable Y ∧
      ProbeTop Y.obj.obj.obj (fun i => (a i : ℤ)) ∧
      (∃ v, QuantumGroup.Lusztig.GradedHighest a Y.obj.obj.obj.obj v) ∧
      ∀ z : ℂ, orderOf (z ^ 2) = t.lacing * (k + t.dualCoxeter) →
        (pivotCharacter Y.obj.obj.obj z ≠ 0 ↔
          t.lacing * t.level (fun i => a i + 1) < orderOf (z ^ 2)) ∧
        (orderOf (z ^ 2) ≤ t.lacing * t.level (fun i => a i + 1) →
          NegligibleMorphism h.alcoveRibbon (𝟙 Y) ∧
          ∀ f : Y ⟶ Y, h.alcoveRibbon.toBraidingTwist.toPivotal.leftTrace f = 0 ∧
            h.alcoveRibbon.toBraidingTwist.toPivotal.rightTrace f = 0) := by
  obtain ⟨Y,d,p,_,v,e⟩ := h.exists_indecomposable_top a ha
  refine ⟨Y,(h.alcoveTensor_indecomposable_iff Y).mpr d,p,v,fun z hz => ?_⟩
  have eq := (alcoveTensor_dim_ne_zero_iff d).symm.trans e
  rw [hz, Nat.mul_lt_mul_left t.lacing_pos, ← t.level_le_iff_shifted,
    Nat.mul_le_mul_left_iff t.lacing_pos]
  refine ⟨(alcoveTensor_pivotCharacter_ne_zero_iff d hz).trans eq,fun hw => ?_⟩
  have ne := (alcoveTensor_negligible_iff d).mpr (fun b =>
    hw.not_gt ((t.level_le_iff_shifted _ _).mp (eq.mp b)))
  exact ⟨(negligibleObject_iff_id _ _).mp ne,fun f =>
    ⟨ne f, (h.alcoveRibbon.isTraceSpherical f).symm.trans (ne f)⟩⟩

end LongestAction
end CatLib.WZW.DynkinType
