/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:46:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurveAvoidance
public import CatLib.FusionCategory.Frobenius.CoordinateProbes

/-! # Transverse root parameters and tangent directions on coordinate charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open MvPolynomial IsLocalRing

variable {k F E J : Type} [Field k] [Field F] [Field E] [Algebra k E] [Algebra F E]
    {V : ValuationSubring E} {t : E} {p m n : ℕ} {x : J → k} {v : J → E} {j : J}

variable {B : MvPolynomial J k} {u : E} {r : ℕ}

def level (x : J → k) (m : ℕ) : ℕ := if ∀ i, x i ≠ 0 then 1 else m

theorem level_pos (x : J → k) (pos : 0 < m) : 0 < level x m := by
  unfold level; split <;> omega

theorem level_cop (x : J → k) (cop : p.Coprime m) : p.Coprime (level x m) := by
  unfold level
  split
  · simp
  exact cop

theorem Line.constant (h : Line k F V t) {a : k} (ne : a ≠ 0) :
    V.valuation (algebraMap k E a) = 1 := by
  refine le_antisymm ((V.valuation_le_one_iff _).mpr (h.constants _)) ?_
  have inv := (V.valuation_le_one_iff _).mpr (h.constants a⁻¹)
  have nz := V.valuation.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap k E).injective).mpr ne)
  rwa [map_inv₀,map_inv₀,inv_le_one₀ nz] at inv

structure Direction (F : Type) [Field F] [Algebra F E] (V : ValuationSubring E)
    (t : E) (m : ℕ) (j : J) (x : J → k) (u : E) (r : ℕ) : Prop where
  parameter : Parameter V u
  grid : ∀ y ∈ tame F V (level x m), Value V u r y
  transverse : x j = 0 → u^m = t ∧ r = 1
  tangent : x j ≠ 0 → u = t ∧ r = level x m

theorem Line.direction [Fact p.Prime] [CharP E p] [IsAlgClosed E]
    (h : Line k F V t) (pos : 0 < m) (cop : p.Coprime m) (j : J) (x : J → k) :
    ∃ u r, Direction F V t m j x u r := by
  by_cases a : x j = 0
  · obtain ⟨u,e⟩ := IsAlgClosed.exists_pow_nat_eq t pos
    have lv : level x m = m := by simp [level,show ¬∀ i, x i ≠ 0 from fun w => w j a]
    refine ⟨u,1,⟨?_,?_⟩,fun y hy => ?_,fun _ => ⟨e,rfl⟩,fun b => (b a).elim⟩
    · exact fun d => h.parameter.ne (by rw [← e,d,zero_pow pos.ne'])
    · have l := h.parameter.small
      rw [← e,map_pow] at l
      exact lt_of_not_ge fun w => l.not_ge (one_le_pow₀ w)
    rw [lv] at hy
    exact h.orders.root_value cop pos e hy
  exact ⟨t,level x m,h.parameter,fun _ w =>
    h.orders.tame_value (level_cop x cop) (level_pos x pos) w,
    fun d => (a d).elim,fun _ => ⟨rfl,rfl⟩⟩

namespace Direction

variable (g : Direction F V t m j x u r)
include g

omit [Algebra k E] in
theorem case_ne (ne : r ≠ 1) :
    x j ≠ 0 ∧ u = t ∧ ¬∀ i, x i ≠ 0 := by
  have w : x j ≠ 0 := fun e => ne (g.transverse e).2
  exact ⟨w,(g.tangent w).1,fun h => ne ((g.tangent w).2.trans (by simp [level,h]))⟩

omit [Algebra k E] in
theorem coprime (cop : p.Coprime m) : p.Coprime r := by
  by_cases h : x j = 0
  · rw [(g.transverse h).2]; simp
  rw [(g.tangent h).2]
  exact level_cop _ cop

theorem rational (h : Line k F V t) (c : k) :
    (algebraMap k E (x j) + algebraMap k E c * u)^m ∈ (algebraMap F E).fieldRange := by
  by_cases a : x j = 0
  · rw [a,map_zero,zero_add,mul_pow,(g.transverse a).1]
    exact (algebraMap F E).fieldRange.mul_mem
      ((algebraMap F E).fieldRange.pow_mem (h.base c) _) h.rational
  rw [(g.tangent a).1]
  let S := (algebraMap F E).fieldRange
  exact S.pow_mem (S.add_mem (h.base _) (S.mul_mem (h.base _) h.rational)) _

end Direction

end Axis

end CatLib.Frobenius.External.Companion.Specialization
