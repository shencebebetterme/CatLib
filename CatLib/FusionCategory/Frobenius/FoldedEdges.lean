/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 09:10:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveChamber

/-! # Comparing edge values on a common summand of the affine actions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Five
open Hodge Sphere Boundary groupCohomology Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {r : ℕ} {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Ordered r 5) V} {b : cocycles₁ (Rep.of ρ)}
    {q : Ordered r 5 →* G} {L : End ℂ V}

structure Factors (ρ : Representation ℂ (Ordered r 5) V) (b : cocycles₁ (Rep.of ρ))
    (q : Ordered r 5 →* G) (L : End ℂ V) : Prop where
  linear : ∀ {g h}, q g = q h → ∀ v, L (ρ g v) = ρ h (L v)
  shift : ∀ {g h}, q g = q h → L (b g) = b h

namespace Factors

variable (a : Factors ρ b q L) (S : FourForms V r) (ss : EdgeSemisimple ρ chart)
    {s x y k i j : Diagonal}

include a

theorem same (e : Edge s x y) (f : Edge k i j)
    (u : q (chart.loopAt r x) = q (chart.loopAt r i))
    (v : q (chart.loopAt r y) = q (chart.loopAt r j)) :
    L ((S.form _ (ss e)).value (restrict b (chart.edge r e))) =
      (S.form _ (ss f)).value (restrict b (chart.edge r f)) := by
  have eq : q.comp (chart.edge r e) = q.comp (chart.edge r f) := by
    apply Four.hom_ext
    · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,(chart.endpoints r e).1,(chart.endpoints r f).1,u]
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,(chart.endpoints r e).2,(chart.endpoints r f).2,v]
  refine S.flat _ _ (ss e) (ss f) L (fun g => a.linear (DFunLike.congr_fun eq g))
    (restrict b (chart.edge r e)) (restrict b (chart.edge r f)) ⟨0,?_⟩ false true 1
  intro g
  rw [map_zero,sub_zero]
  exact sub_eq_zero.mpr (a.shift (DFunLike.congr_fun eq g))

theorem opposite (e : Edge s x y) (f : Edge k i j)
    (u : q (chart.loopAt r x) = q (chart.loopAt r j))
    (v : q (chart.loopAt r y) = q (chart.loopAt r i)) :
    -L ((S.form _ (ss e)).value (restrict b (chart.edge r e))) =
      (S.form _ (ss f)).value (restrict b (chart.edge r f)) := by
  have eq : (q.comp (chart.edge r e)).comp (Four.turnPair r) = q.comp (chart.edge r f) := by
    apply Four.hom_ext
    · simp only [MonoidHom.comp_apply,(Four.turnPair_endpoints r).1,
        (chart.endpoints r e).2,(chart.endpoints r f).1,v]
    simp only [MonoidHom.comp_apply,(Four.turnPair_endpoints r).2,
      (chart.endpoints r e).1,(chart.endpoints r f).2,u]
  have h := S.swap _ _ (ss e) (ss f) L (fun g => a.linear (DFunLike.congr_fun eq g))
    (restrict b (chart.edge r e)) (restrict b (chart.edge r f)) ⟨0,fun g => by
      rw [map_zero,sub_zero]
      exact sub_eq_zero.mpr (a.shift (DFunLike.congr_fun eq g))⟩ false true 1
  rw [map_one] at h
  have sum := congrArg L ((S.form _ (ss e)).toIntegral.opposite false true (restrict b (chart.edge r e)))
  rw [map_add,map_zero] at sum
  exact (neg_eq_of_add_eq_zero_right sum).trans h

end Factors
end CatLib.Frobenius.External.Five
