/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:57:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallEquations

/-! # Exact zeros for equations with coefficients in the parameter field -/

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

theorem cancel_constants (u : I → k) (d : MvPolynomial J k) :
    MvPolynomial.map (eval u) (MvPolynomial.map C d) = d := by
  have e : (MvPolynomial.eval u).comp C = RingHom.id k := by
    apply RingHom.ext
    intro x
    exact eval_C x
  rw [map_map,e,map_id]

theorem numerator (ind : AlgebraicIndependent k z)
    (f : MvPolynomial I (fixedField k z)) :
    ∃ d : MvPolynomial J k, aeval z d ≠ 0 ∧
    ∃ p : MvPolynomial J (MvPolynomial I k), ∀ u : I → k,
      aeval z (MvPolynomial.map (eval u) p) =
        eval (algebraMap k N ∘ u) (MvPolynomial.map (fixedField k z).val.toRingHom f) * aeval z d := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨a,b,n,_,e⟩ := Axis.rational_fraction c.2
    refine ⟨b,(map_eq_zero_iff _ ind).not.mpr n,MvPolynomial.map C a,fun u => ?_⟩
    rw [cancel_constants,map_C,eval_C,mul_comm]
    exact e.symm
  | add f q t v =>
    obtain ⟨d,n,p,e⟩ := t
    obtain ⟨r,b,a,w⟩ := v
    refine ⟨d*r,by rw [map_mul]; exact mul_ne_zero n b,
      p * MvPolynomial.map C r + a * MvPolynomial.map C d,fun u => ?_⟩
    rw [map_add,map_mul,map_mul,cancel_constants,cancel_constants,map_add,map_mul,map_mul,e,w,
      map_add,map_add,map_mul]
    ring
  | mul_X a i h =>
    obtain ⟨d,n,p,e⟩ := h
    refine ⟨d,n,p*C (X i),fun u => ?_⟩
    rw [map_mul,map_C,eval_X,map_mul,aeval_C,e,map_mul,map_X,map_mul,eval_X,comp_apply]
    ring

theorem Gauss.zero [Finite I] [IsAlgClosed k] (g : Gauss V W z)
    (ind : AlgebraicIndependent k z) (f : MvPolynomial I N)
    (c : ∀ d, f.coeff d ∈ fixedField k z)
    (a : ∀ r : N, r ≠ 0 → ∃ u : I → V,
      W.valuation (eval (scalar V N ∘ u) f) < W.valuation r) :
    ∃ u : I → k, eval (algebraMap k N ∘ u) f = 0 := by
  have h : f ∈ Set.range (MvPolynomial.map (fixedField k z).val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro b m
    obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp m
    exact ⟨⟨_,c d⟩,rfl⟩
  obtain ⟨f,rfl⟩ := h
  obtain ⟨d,n,p,e⟩ := numerator ind f
  obtain ⟨u,t⟩ := g.solves p (by
    intro r nz
    obtain ⟨u,j⟩ := a _ (div_ne_zero nz n)
    refine ⟨u,?_⟩
    rw [e,map_mul]
    rw [map_div₀,lt_div_iff₀ (W.valuation.pos_iff.mpr n)] at j
    exact j)
  refine ⟨u,?_⟩
  have w := e u
  rw [t,map_zero,eq_comm] at w
  exact (mul_eq_zero.mp w).resolve_right n

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
