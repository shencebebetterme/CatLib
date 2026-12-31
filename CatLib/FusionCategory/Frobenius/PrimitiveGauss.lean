/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:42:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaussReduction
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Primitive polynomial numerators in the vertical valuation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing MvPolynomial
variable {J k N : Type} [Field k] [Field N] [Algebra k N]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N}

theorem primitive (V : ValuationSubring k) {f : MvPolynomial J k} (h : f ≠ 0) :
    ∃ (c : k) (u : MvPolynomial J V), c ≠ 0 ∧ f = C c * MvPolynomial.map V.subtype u ∧
      MvPolynomial.map (residue V) u ≠ 0 := by
  obtain ⟨d,m,l⟩ := f.support.exists_max_image (fun e => V.valuation (f.coeff e))
    (support_nonempty.mpr h)
  let c := f.coeff d
  have nc : c ≠ 0 := mem_support_iff.mp m
  have ex : C c⁻¹ * f ∈ Set.range (MvPolynomial.map V.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    obtain ⟨e,_,rfl⟩ := mem_coeffs_iff.mp ha
    rw [coeff_C_mul]
    refine ⟨⟨_,(V.valuation_le_one_iff _).mp ?_⟩,rfl⟩
    change V.valuation (c⁻¹ * f.coeff e) ≤ 1
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ (V.valuation.pos_iff.mpr nc),mul_one]
    by_cases v : e ∈ f.support
    · exact l e v
    rw [notMem_support_iff.mp v,map_zero]
    exact zero_le
  obtain ⟨u,eu⟩ := ex
  refine ⟨c,u,nc,by rw [eu,← mul_assoc,← map_mul,mul_inv_cancel₀ nc,map_one,one_mul],?_⟩
  have e : u.coeff d = 1 := by
    apply Subtype.ext
    change V.subtype (u.coeff d) = 1
    rw [← coeff_map,eu,coeff_C_mul]
    exact inv_mul_cancel₀ nc
  intro z
  have t := congrArg (fun f : MvPolynomial J (ResidueField V) => f.coeff d) z
  simp only [coeff_map,e,map_one,AddMonoidAlgebra.coeff_zero] at t
  exact one_ne_zero t

namespace Gauss

variable (h : Gauss V W z)
include h

theorem norm_one {f : MvPolynomial J V} (u : MvPolynomial.map (residue V) f ≠ 0) :
    W.valuation (atVars V z f) = 1 :=
  le_antisymm ((W.valuation_le_one_iff _).mpr (h.integral _))
    (le_of_not_gt fun v => u ((h.small _).mp v))

theorem scaled {f : MvPolynomial J k} (ne : f ≠ 0) :
    ∃ (c : k) (u : MvPolynomial J V), c ≠ 0 ∧ aeval z f = algebraMap k N c * atVars V z u ∧
      W.valuation (atVars V z u) = 1 := by
  obtain ⟨c,u,hc,eq,hv⟩ := primitive V ne
  exact ⟨c,u,hc,by rw [eq,map_mul,aeval_C,evaluate_map],h.norm_one hv⟩

theorem constant_size (f : MvPolynomial J k) :
    ∃ c : k, W.valuation (aeval z f) = W.valuation (algebraMap k N c) := by
  by_cases e : f = 0
  · exact ⟨0,by simp [e]⟩
  obtain ⟨a,u,_,eq,t⟩ := h.scaled e
  exact ⟨a,by rw [eq,map_mul,t,mul_one]⟩

theorem polynomial {f : MvPolynomial J k} (m : aeval z f ∈ W) :
    ∃ u : MvPolynomial J V, MvPolynomial.map V.subtype u = f := by
  by_cases e : f = 0
  · exact ⟨0,by simp [e]⟩
  obtain ⟨c,u,_,eq,hv⟩ := primitive V e
  rw [eq,map_mul,aeval_C,evaluate_map,← W.valuation_le_one_iff,map_mul,h.norm_one hv,mul_one] at m
  exact ⟨C ⟨c,(h.regular c).mp ((W.valuation_le_one_iff _).mp m)⟩ * u,
    by rw [map_mul,map_C,eq]; rfl⟩

theorem size {x : N} (hx : x ∈ IntermediateField.adjoin k (range z)) :
    ∃ c : k, W.valuation x = W.valuation (algebraMap k N c) := by
  obtain ⟨a,b,rfl⟩ := (IntermediateField.mem_adjoin_range_iff k z x).mp hx
  obtain ⟨c,hc⟩ := h.constant_size a
  obtain ⟨d,hd⟩ := h.constant_size b
  exact ⟨c/d,by rw [map_div₀,map_div₀,map_div₀,hc,hd]⟩

theorem scale [IsAlgClosed k] [Algebra.IsAlgebraic (IntermediateField.adjoin k (range z)) N] (x : N) :
    ∃ a : k, W.valuation x = W.valuation (algebraMap k N a) := by
  by_cases e : x = 0
  · exact ⟨0,by simp [e]⟩
  obtain ⟨m,a,p,t⟩ := ValuedDescent.value_power
    (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x) e W
  obtain ⟨b,eb⟩ := h.size a.2
  obtain ⟨c,r⟩ := IsAlgClosed.exists_pow_nat_eq b p
  refine ⟨c,?_⟩
  apply (pow_left_inj₀ zero_le zero_le p.ne').mp
  rw [← map_pow,t,← map_pow,← map_pow,r]
  exact eb

theorem scales {G : Type} [Group G] {ρ : G →* RingAut N} [IsAlgClosed k]
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (range z)) N]
    (fixed : ∀ a : k, algebraMap k N a ∈ invariants ρ) : Scales ρ W := by
  intro x
  obtain ⟨c,e⟩ := h.scale x
  exact ⟨_,fixed c,e⟩

end Gauss

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
