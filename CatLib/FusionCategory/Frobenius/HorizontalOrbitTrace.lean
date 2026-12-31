/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:19:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DominantConjugate

/-! # Orders of functions by a trace over the horizontal orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable [Finite G] [IsAlgClosed k] [CharZero k] (gal : Over ρ (fixedField k (pt t)))
    (h : constants k U) (small : U.valuation t < 1)
    (pos : 0 < m) (pow : ∀ g, stationary ρ U g → g ^ m = 1)
include gal h small pos pow

/-- The leading coefficients of the summands at the selected point
are one on its inertia group and zero on every other coset. -/
theorem orbit_trace (x : N) (nz : x ≠ 0) :
    ∃ z ∈ invariants ρ, U.valuation z = U.valuation x ^ m := by
  let _ := Fintype.ofFinite G
  obtain ⟨w,v,lt⟩ := strict_outside gal h small x nz
  have n : w ≠ 0 := U.valuation.ne_zero_iff.mp (by rw [v]; exact U.valuation.ne_zero_iff.mpr nz)
  have a (g : G) : ∃ b : U, residue U b = (if stationary ρ U g then 1 else 0) ∧
      b.val * w^m = ρ g (w^m) := by
    split_ifs with e
    · exact e.lead ((h.divisor small).many gal.constants) gal.constants pos (pow g e) n
    have s : U.valuation (ρ g (w^m) / w^m) < 1 := by
      rw [map_div₀,div_lt_one₀ (U.valuation.pos_iff.mpr (pow_ne_zero _ n)),map_pow,map_pow,map_pow]
      exact pow_lt_pow_left₀ (lt g e) zero_le pos.ne'
    refine ⟨⟨_,(U.valuation_le_one_iff _).mp s.le⟩,?_,div_mul_cancel₀ _ (pow_ne_zero _ n)⟩
    rw [residue_eq_zero_iff,U.valuation_lt_one_iff]
    exact s
  choose b hb eq using a
  let I := Finset.univ.filter (stationary ρ U)
  have ne : (0:ℕ) < I.card :=
    Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stationary.one _ _⟩⟩
  have u : IsUnit (∑ g, b g) := by
    rw [← residue_ne_zero_iff_isUnit,map_sum]
    simp only [hb,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [← map_natCast h.map,map_ne_zero_iff _ h.map.injective]
    exact Nat.cast_ne_zero.mpr ne.ne'
  have e : (∑ g, b g : U).val * w^m = ∑ g, ρ g (w^m) := by
    change U.toSubring.subtype _ * w^m = _
    rw [map_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => eq g
  refine ⟨∑ g, ρ g (w^m),fun a => ?_,?_⟩
  · rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => by
      change _ = ρ (a*g) (w^m)
      rw [map_mul]; rfl
  rw [← e,map_mul,(U.valuation_eq_one_iff _).mp u,one_mul,map_pow,v]

theorem horizontal_scales (root : y ^ m = t) (ne : t ≠ 0) :
    Scales (ρ.comp (keeps ρ (pt y)).subtype) U := by
  intro x
  by_cases z : x = 0
  · exact ⟨0,zero_mem _,by rw [z]⟩
  obtain ⟨a,fix,e⟩ := orbit_trace gal h small pos pow x z
  have na := U.valuation.ne_zero_iff.mp (show U.valuation a ≠ 0 by
    rw [e]; exact pow_ne_zero _ (U.valuation.ne_zero_iff.mpr z))
  obtain ⟨i,j,q⟩ := (h.divisor small).cyclic gal a fix na
  rw [aeval_X,pt,← root,e,map_pow,← pow_mul,← pow_mul,mul_comm m i,mul_comm m j,
    pow_mul,pow_mul,← mul_pow] at q
  have eq := (pow_left_inj₀ zero_le zero_le pos.ne').mp q
  refine ⟨y^j/y^i,fun g => ?_,?_⟩
  · change ρ g.val (y^j/y^i) = _
    rw [map_div₀,map_pow,map_pow,show ρ g.val y = y from g.property ()]
  have ny : y ≠ 0 := fun z => ne (by rw [← root,z,zero_pow pos.ne'])
  rw [map_div₀,map_pow,map_pow,eq_div_iff (pow_ne_zero _ (U.valuation.ne_zero_iff.mpr ny))]
  exact eq

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
