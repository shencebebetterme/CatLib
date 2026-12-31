/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:42:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorPowers

/-! # The rank one condition over a Gauss valuation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

theorem cofinal_of_common_base {a : N} (n : a ≠ 0) (s : W.valuation a < 1)
    (t : ∀ x : N, x ≠ 0 → ∃ i j m : ℕ, 0 < m ∧
      W.valuation x ^ m * W.valuation a ^ j = W.valuation a ^ i) : Cofinal W := by
  intro x l y r
  by_cases z : x = 0
  · exact ⟨1,by rw [z,map_zero,pow_one]; exact W.valuation.pos_iff.mpr r⟩
  by_cases b : 1 < W.valuation y
  · exact ⟨0,by rw [pow_zero]; exact b⟩
  obtain ⟨i,j,m,p,h⟩ := t x z
  obtain ⟨k,u,d,q,g⟩ := t y r
  have v := W.valuation.pos_iff.mpr n
  have e : j < i := lt_of_not_ge fun o => by
    have c := pow_le_pow_of_le_one v.le s.le o
    rw [← h] at c
    exact (mul_lt_of_lt_one_left (pow_pos v j) (pow_lt_one₀ zero_le l p.ne')).not_ge c
  have h' : W.valuation x ^ m ≤ W.valuation a := by
    apply le_of_mul_le_mul_right _ (pow_pos v j)
    rw [h,← pow_succ']
    exact pow_le_pow_of_le_one v.le s.le e
  have g' : W.valuation a ^ k ≤ W.valuation y := by
    rw [← g]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ v.le s.le)).trans
      (by simpa using pow_le_pow_of_le_one (zero_le : 0 ≤ W.valuation y) (le_of_not_gt b) q)
  refine ⟨m*(k+1),?_⟩
  rw [pow_mul]
  exact (pow_le_pow_left₀ zero_le h' _).trans_lt
    ((pow_lt_pow_right_of_lt_one₀ v s (Nat.lt_succ_self k)).trans_le g')

namespace Gauss
variable (g : Gauss V W z)
include g

theorem compare (a b : k) :
    W.valuation (algebraMap k N a) ≤ W.valuation (algebraMap k N b) ↔
    V.valuation a ≤ V.valuation b := by
  by_cases n : b = 0
  · simp [n]
  have v := V.valuation.pos_iff.mpr n
  have w := W.valuation.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap k N).injective).mpr n)
  have r := g.regular (a/b)
  rwa [← W.valuation_le_one_iff,← V.valuation_le_one_iff,map_div₀,map_div₀,map_div₀,
    div_le_iff₀ w,div_le_iff₀ v,one_mul,one_mul] at r

theorem compare_lt (a b : k) :
    W.valuation (algebraMap k N a) < W.valuation (algebraMap k N b) ↔
    V.valuation a < V.valuation b := by rw [← not_le,← not_le,g.compare]

theorem cofinal [IsAlgClosed k] [Algebra.IsAlgebraic (fixedField k z) N] (h : Cofinal V) :
    Cofinal W := by
  intro x s y n
  obtain ⟨a,r⟩ := g.scale x
  obtain ⟨b,t⟩ := g.scale y
  have w : V.valuation a < 1 := by
    rw [← map_one V.valuation,← g.compare_lt,map_one,map_one,← r]
    exact s
  obtain ⟨m,e⟩ := h a w b (by
    intro z; rw [z,map_zero,map_zero] at t; exact n (W.valuation.zero_iff.mp t))
  rw [← map_pow,← g.compare_lt,map_pow,map_pow,← r,← t] at e
  exact ⟨_,e⟩

end Gauss

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
