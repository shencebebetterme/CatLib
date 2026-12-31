/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:57:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LoopWinding

/-! # Integral orders after pulling back a peripheral loop -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}
variable {G N : Type} [Group G] [Field N] {ρ : G →* RingAut N}
    {U : Ultrafilter α} {W : ValuationSubring N}
    {φ : N →+* Samples (U : Filter α) u} {x : N}

def Cyclic (ρ : G →* RingAut N) (W : ValuationSubring N) (t : N) : Prop :=
  ∀ z ∈ invariants ρ, z ≠ 0 → ∃ a b : ℕ, W.valuation z * W.valuation t ^ a = W.valuation t ^ b

variable {k : Type} [Field k] [Algebra k N] {F : IntermediateField k N} {m : ℕ} {t y : N}
    [Finite G]

theorem Cyclic.integral (d : Cyclic ρ W t) (small : W.valuation t < 1) (nz : t ≠ 0)
    (gal : Over ρ F) (m : x ∈ W) (n : x ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ W.valuation (x^a) = W.valuation t ^ b := by
  have := gal.algebraic
  obtain ⟨a,z,p,e⟩ := ValuedDescent.value_power (Algebra.IsAlgebraic.isAlgebraic (R := F) x) n W
  have ne : z.val ≠ 0 := fun h => W.valuation.ne_zero_iff.mpr (pow_ne_zero a n)
    (e.trans ((congrArg W.valuation h).trans W.valuation.map_zero))
  obtain ⟨u,v,q⟩ := d _ ((gal.fixed _).mpr z.2) ne
  change _ = W.valuation z.val at e
  rw [← e] at q
  have pos := W.valuation.pos_iff.mpr nz
  have l : u ≤ v := by
    by_contra! h
    exact (pow_right_strictAnti₀ pos small h).not_ge (by
      change W.valuation t ^ v ≤ W.valuation t ^ u
      rw [← q]
      exact mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).mpr (W.pow_mem m a)))
  refine ⟨a,v-u,p,mul_right_cancel₀ (pow_ne_zero u pos.ne') ?_⟩
  rw [← pow_add,Nat.sub_add_cancel l,q]

variable (h : Centered φ W) (gal : Over ρ F) (units : ManyUnits ρ W)
    (base : ∀ a ∈ invariants ρ, a ∈ W → a ∈ ring φ)
    (d : Cyclic ρ W t) (small : W.valuation t < 1) (nz : t ≠ 0)
    (turn : Winds (φ t) m) (root : y ^ m = t)

include h gal units base d small nz turn root

theorem measured (loop : Loop (φ x)) (xm : x ∈ W) (n : x ≠ 0) :
    ∃ j : ℕ, W.valuation x = W.valuation (y^j) := by
  obtain ⟨a,b,p,e⟩ := d.integral small nz gal xm n
  have r : Leading (φ (x^a / t^b)) := h.units units base (by
    rw [map_div₀,e,map_pow,div_self (pow_ne_zero _ (W.valuation.ne_zero_iff.mpr nz))])
  obtain ⟨j,eq⟩ := divides (b := φ (x^a / t^b)) (k := b) p.ne' turn loop (by
    rw [← map_pow,← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ nz)]) r
  refine ⟨j,(pow_left_inj₀ zero_le zero_le p.ne').mp ?_⟩
  rw [← map_pow,e,← root,map_pow,map_pow,← pow_mul,← pow_mul,Nat.mul_comm m,eq,Nat.mul_comm j]

theorem scales (H : Subgroup G) (fixed : y ∈ invariants (ρ.comp H.subtype))
    (loops : ∀ x, Loop (φ x)) : Scales (ρ.comp H.subtype) W := by
  intro x
  by_cases e : x = 0
  · exact ⟨0,Subring.zero_mem _,by rw [e]⟩
  rcases W.mem_or_inv_mem x with a|a
  · obtain ⟨j,v⟩ := measured h gal units base d small nz turn root (loops _) a e
    exact ⟨_,pow_mem fixed j,v⟩
  obtain ⟨j,v⟩ := measured h gal units base d small nz turn root (loops _) a (inv_ne_zero e)
  refine ⟨(y^j)⁻¹,fun g => ?_,by rw [map_inv₀,← v,map_inv₀,inv_inv]⟩
  rw [map_inv₀,map_pow,fixed g]

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
