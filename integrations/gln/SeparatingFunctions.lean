/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:25:27 +08:00
-/
import integrations.gln.CurveValues
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

/-! # Separating two geometric points by a regular function

Riemann–Roch is used only for the existence of a separating function
on each individual curve. The height reduction already worked out for
tame covers removes any dependence on the genus in the sample size.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
variable [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]
variable {p n : ℕ} {B : Type} {b : B → K}

theorem exists_above (a : Option K) : ∃ w : HPlace K E, loc w = a := by
  obtain ⟨S,e,h,_,s⟩ := (fundamentalIdentityRamification_holds K (RatFunc K) E
    RatFuncLinearPrimes.isFunField inferInstance inferInstance).2 (line a)
  have nz := Module.finrank_pos (R := RatFunc K) (M := E)
  rw [← s] at nz
  obtain ⟨w,m⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun q => by simp [q] at nz
  exact ⟨w,(loc_iff w _).mpr ((h w).mp m)⟩

theorem can_lower (D : HDiv K E) (w : HPlace K E)
    {g : ℕ} (gen : IsGenus K E (g : ℤ)) (big : 2 * (g : ℤ) ≤ D.deg) :
    ∃ z : E, InL D z ∧ ¬InL (D - Finsupp.single w 1) z := by
  let D' := D - Finsupp.single w 1
  by_contra! e
  have l : LSp D ≤ LSp D' := fun z m =>
    (CPMove_mem D' z).mpr (e z ((CPMove_mem D z).mp m))
  have := (gen.1 D').1
  have lt := Submodule.finrank_mono l
  have eq : D'.deg = D.deg - 1 := by
    simp [D',CPMove_deg_sub,CPMove_deg_single,(CBaseT_base K E (curve K E)).2.2.2.2.2.1]
  have r := PadicSections.K.riemann_roch_large_degree K E (curve K E) g gen
  have r₁ := r D (by omega)
  have r₂ := r D' (by omega)
  omega

theorem separates_two (v w : HPlace K E) (ne : v ≠ w)
    (vf : loc v ≠ none) (wf : loc w ≠ none) :
    ∃ z : E, (∀ u : HPlace K E, loc u ≠ none → z ∈ u.val) ∧
      v.val.valuation z < 1 ∧ ¬w.val.valuation z < 1 := by
  obtain ⟨t,ht⟩ := exists_above (K := K) (E := E) none
  have tv : t ≠ v := fun e => vf (e ▸ ht)
  have tw : t ≠ w := fun e => wf (e ▸ ht)
  obtain ⟨g,gen⟩ := (CBaseT_base K E (curve K E)).1
  let D : HDiv K E := Finsupp.single t (2 * (g : ℤ)+1) - Finsupp.single v 1
  have deg : 2 * (g : ℤ) ≤ D.deg := by
    unfold D
    rw [CPMove_deg_sub,CPMove_deg_single,CPMove_deg_single]
    simp [(CBaseT_base K E (curve K E)).2.2.2.2.2.1]
  obtain ⟨z,m,h⟩ := can_lower D w gen deg
  refine ⟨z,fun u e => ?_,?_,?_⟩
  · obtain ⟨r,hr⟩ := unif (curve K E) u
    have le := m u r hr
    have tu : t ≠ u := fun a => e (a ▸ ht)
    rw [← u.val.valuation_le_one_iff]
    by_cases y : v = u
    · subst u
      simpa [D,Finsupp.single_apply,tv] using le.trans (show v.val.valuation r ^ (-D v) ≤ 1 by
        simpa [D,Finsupp.single_apply,tv] using hr.1.le)
    simpa [D,Finsupp.single_apply,tu,y] using le
  · obtain ⟨r,hr⟩ := unif (curve K E) v
    have le := m v r hr
    simp [D,tv] at le
    exact le.trans_lt hr.1
  · intro pos
    apply h
    intro u r hr
    by_cases y : w = u
    · subst u
      simpa [D,Finsupp.single_apply,tw,ne] using hr.2 _ pos
    simpa [Finsupp.single_apply,y] using m u r hr

namespace Bounds
variable (H : Bounds K E p n b)

theorem exhaustive (z : E) (good : ∀ u : HPlace K E, loc u ≠ none → z ∈ u.val) :
    ∃ h : ℕ, z ∈ H.marks.level h := by
  let D := divisor (curve K E) z
  let h := D.support.sup (fun u => (D u).natAbs)
  refine ⟨h,H.marks.mem_level.mpr fun w => ?_⟩
  unfold Marked.budgetAt
  split
  · rename_i e
    rw [neg_zero]
    exact (regular _ w z).mpr (good w (at_ordinary (b := b) e))
  right
  change -(h : ℤ) ≤ D w
  by_cases m : w ∈ D.support
  · have l : (D w).natAbs ≤ h := Finset.le_sup (f := fun u => (D u).natAbs) m
    omega
  rw [Finsupp.notMem_support_iff.mp m]
  omega

theorem point_injective {v w : HPlace K E} (vf : loc v ≠ none) (wf : loc w ≠ none)
    (e : ∀ h, ∀ z ∈ H.marks.level h, v.val.valuation z < 1 → w.val.valuation z < 1) : v = w := by
  by_contra ne
  obtain ⟨z,h,m,t⟩ := separates_two v w ne vf wf
  obtain ⟨d,z'⟩ := H.exhaustive _ h
  exact t (e d z z' m)

end Bounds

end CatLib.Frobenius.Gln.TameLine
