/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:58:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RationalEquations

/-! # Closedness of bounded degree sections inside a finite extension -/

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

theorem finite_parameters [Finite J] (gal : Over ρ (fixedField k z)) (V : ValuationSubring k)
    (d : ℕ) :
    ∃ (n : ℕ) (F : MvPolynomial (Fin n) N),
      (∀ g, MvPolynomial.map (ρ g).toRingHom F = F) ∧
      (∀ u : Fin n → k, eval (algebraMap k N ∘ u) F ∈ invariants ρ) ∧
      ∀ p : MvPolynomial J V, p.totalDegree ≤ d → ∃ u : Fin n → V,
        eval (scalar V N ∘ u) F = atVars V z p := by
  let S := restrictTotalDegree J V d
  obtain ⟨n,t,h⟩ := Module.Finite.exists_fin (R := V) (M := S)
  let F : MvPolynomial (Fin n) N := ∑ i, X i * C (atVars V z (t i).val)
  refine ⟨n,F,fun g => ?_,fun u g => ?_,fun p hp => ?_⟩
  · unfold F
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_X,map_C]
    exact congrArg (fun y => X i * C y) (fixed_atVars gal (t i).val g)
  · unfold F
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,eval_X,eval_C,map_mul,comp_apply,gal.constants _ g,fixed_atVars gal _ g]
  let y : S := ⟨_,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  have m : y ∈ Submodule.span V (range t) := by rw [h]; exact Submodule.mem_top
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun V).mp m
  refine ⟨c,?_⟩
  have l := congrArg S.subtype e
  rw [map_sum] at l
  change ∑ i, (c i • (t i).val) = p at l
  unfold F
  rw [← l,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,eval_X,eval_C,comp_apply,← C_mul',map_mul,atVars,eval₂Hom_C]

variable [Fintype G]

def orbitEquation (ρ : G →* RingAut N) (F : MvPolynomial I N) (x : N) :=
  ∏ g, (F - C (ρ g x))

theorem equation_fixed {F : MvPolynomial I N}
    (m : ∀ g, MvPolynomial.map (ρ g).toRingHom F = F) (x : N) (d) :
    (orbitEquation ρ F x).coeff d ∈ invariants ρ := by
  intro g
  change (ρ g).toRingHom _ = _
  rw [← coeff_map,orbitEquation,map_prod]
  apply congrArg (fun p : MvPolynomial I N => p.coeff d)
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => by
    rw [map_sub,m,map_C,Equiv.coe_mulLeft,map_mul,RingAut.mul_apply]
    rfl

theorem equation_small {F : MvPolynomial I N} {y : I → N} (u : eval y F ∈ W)
    (b : x ∈ bounded ρ W) : W.valuation (eval y (orbitEquation ρ F x)) ≤ W.valuation (x - eval y F) := by
  rw [orbitEquation,map_prod,map_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ (1:G)),
    map_sub (MvPolynomial.eval y),eval_C,map_one,RingAut.one_apply,Valuation.map_sub_swap _ x]
  apply mul_le_of_le_one_right zero_le
  apply Finset.prod_le_one
  intro g _
  rw [map_sub (MvPolynomial.eval y),eval_C]
  exact (W.valuation_le_one_iff _).mpr (W.toSubring.sub_mem u (bounded_iff.mp b g))

theorem Gauss.closed [Finite J] [IsAlgClosed k] (g : Gauss V W z)
    (gal : Over ρ (fixedField k z)) (ind : AlgebraicIndependent k z) (b : x ∈ bounded ρ W)
    (h : ∃ d : ℕ, ∀ r : N, r ≠ 0 → ∃ p : MvPolynomial J V, p.totalDegree ≤ d ∧
      W.valuation (x - atVars V z p) < W.valuation r) : x ∈ invariants ρ := by
  obtain ⟨d,a⟩ := h
  obtain ⟨n,F,m,w,v⟩ := finite_parameters gal V d
  obtain ⟨u,e⟩ := g.zero ind (orbitEquation ρ F x)
    (fun i => (gal.fixed _).mp (equation_fixed m x i)) (by
      intro r nr
      obtain ⟨p,t,l⟩ := a r nr
      obtain ⟨c,q⟩ := v p t
      refine ⟨c,?_⟩
      rw [← q] at l
      exact (equation_small (q.symm ▸ g.integral p) b).trans_lt l)
  rw [orbitEquation,map_prod,Finset.prod_eq_zero_iff] at e
  obtain ⟨i,_,r⟩ := e
  rw [map_sub,eval_C,sub_eq_zero] at r
  have m' : ρ i x ∈ invariants ρ := r ▸ w u
  have f : ρ i x = x := (m' i⁻¹).symm.trans (by
    rw [← RingAut.mul_apply,← map_mul,inv_mul_cancel,map_one,RingAut.one_apply])
  exact f ▸ m'

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
