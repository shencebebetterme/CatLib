/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:56:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaussCoefficients
public import Mathlib.RingTheory.Nullstellensatz

/-! # Solving uniformly small polynomial equations over the constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open MvPolynomial IsLocalRing
variable {J I k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
    {x : N}

private theorem max_scale (W : ValuationSubring N) {r s : N} (n : r ≠ 0) (m : s ≠ 0) :
    ∃ t : N, t ≠ 0 ∧ max (W.valuation r) (W.valuation s) = W.valuation t := by
  rcases le_total (W.valuation r) (W.valuation s) with l|l
  · exact ⟨s,m,max_eq_right l⟩
  exact ⟨r,n,max_eq_left l⟩

theorem eval_bounded (g : Above V W) (p : MvPolynomial I k) :
    ∃ r : N, r ≠ 0 ∧ ∀ u : I → V,
      W.valuation (algebraMap k N (eval (V.subtype ∘ u) p)) ≤ W.valuation r := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    by_cases n : c = 0
    · exact ⟨1,one_ne_zero,by simp [n]⟩
    exact ⟨algebraMap k N c,(map_ne_zero_iff _ (algebraMap k N).injective).mpr n,by simp⟩
  | add a b h e =>
    obtain ⟨r,n,h⟩ := h
    obtain ⟨s,m,e⟩ := e
    obtain ⟨t,v,w⟩ := max_scale W n m
    refine ⟨t,v,fun u => ?_⟩
    rw [map_add,map_add,← w]
    exact (W.valuation.map_add _ _).trans (max_le_max (h u) (e u))
  | mul_X a i h =>
    obtain ⟨r,n,h⟩ := h
    refine ⟨r,n,fun u => ?_⟩
    rw [map_mul,map_mul,map_mul,eval_X]
    exact (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr (g.mem _))).trans (h u)

def controlled (g : Above V W) (f : (I → V) → N) : Ideal (MvPolynomial I k) where
  carrier := {p | ∃ r : N, r ≠ 0 ∧ ∀ u : I → V,
    W.valuation (algebraMap k N (eval (V.subtype ∘ u) p)) ≤ W.valuation r * W.valuation (f u)}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro p q ⟨r,n,h⟩ ⟨s,m,e⟩
    obtain ⟨a,v,w⟩ := max_scale W n m
    refine ⟨a,v,fun u => ?_⟩
    rw [map_add,map_add,← w]
    exact (W.valuation.map_add _ _).trans (max_le
      ((h u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
      ((e u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)))
  smul_mem' := by
    rintro p q ⟨r,n,h⟩
    obtain ⟨s,m,e⟩ := eval_bounded g p
    refine ⟨s*r,mul_ne_zero m n,fun u => ?_⟩
    rw [smul_eq_mul,map_mul,map_mul,map_mul,map_mul,mul_assoc]
    exact mul_le_mul (e u) (h u) zero_le zero_le

theorem Gauss.solves [Finite I] [IsAlgClosed k] (g : Gauss V W z)
    (P : MvPolynomial J (MvPolynomial I k))
    (h : ∀ r : N, r ≠ 0 → ∃ u : I → V,
      W.valuation (aeval z (MvPolynomial.map (eval (V.subtype ∘ u)) P)) < W.valuation r) :
    ∃ u : I → k, MvPolynomial.map (eval u) P = 0 := by
  let f := fun u : I → V => aeval z (MvPolynomial.map (eval (V.subtype ∘ u)) P)
  have nu : controlled g.above f ≠ ⊤ := by
    rw [Ne,Ideal.eq_top_iff_one]
    rintro ⟨r,n,e⟩
    obtain ⟨u,t⟩ := h _ (inv_ne_zero n)
    have v := e u
    rw [map_one,map_one,map_one] at v
    rw [map_inv₀] at t
    have l := mul_lt_mul_of_pos_left t (W.valuation.pos_iff.mpr n)
    rw [mul_inv_cancel₀ (W.valuation.ne_zero_iff.mpr n)] at l
    exact l.not_ge v
  obtain ⟨M,m,s⟩ := Ideal.exists_le_maximal _ nu
  obtain ⟨u,e⟩ := eq_vanishingIdeal_singleton_of_isMaximal k m
  refine ⟨u,?_⟩
  ext d
  rw [coeff_map]
  change eval u (P.coeff d) = 0
  rw [← aeval_eq_eval,← mem_vanishingIdeal_singleton_iff,← e]
  apply s
  refine ⟨1,one_ne_zero,fun v => ?_⟩
  have l := g.coefficient (MvPolynomial.map (eval (V.subtype ∘ v)) P) d
  rw [coeff_map] at l
  rw [map_one,one_mul]
  exact l

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
