/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:46:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaussCoefficients

/-! # Best approximation in polynomial spaces with the Gauss valuation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open MvPolynomial IsLocalRing
variable {J k N : Type} [Field k] [Field N] [Algebra k N]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {x : N}
    {p q : MvPolynomial J k}
namespace Gauss
variable (g : Gauss V W z)
include g

theorem project_space (S : Submodule k (MvPolynomial J k)) [FiniteDimensional k S]
    (q : MvPolynomial J k) :
    ∃ r ∈ S, ∀ v ∈ S, W.valuation (aeval z (q-r)) ≤ W.valuation (aeval z (q-v)) := by
  suffices ∀ n, Module.finrank k S < n →
      ∃ r ∈ S, ∀ v ∈ S, W.valuation (aeval z (q-r)) ≤ W.valuation (aeval z (q-v)) from
    this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing S q with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro hn
    by_cases b : S = ⊥
    · subst S; exact ⟨0,Submodule.zero_mem _,fun v m => by rw [show v = 0 from m]⟩
    obtain ⟨p,m,r⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
    obtain ⟨d,u,e⟩ := g.pivot r
    let U := S ⊓ LinearMap.ker (lcoeff k d)
    have lt : U < S := lt_of_le_not_ge inf_le_left fun l => u ((l m).2)
    let a := q.coeff d / p.coeff d
    obtain ⟨t,ht,w⟩ := ih U (q-a • p)
      (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt lt) (Nat.le_of_lt_succ hn))
    refine ⟨a • p+t,S.add_mem (S.smul_mem _ m) ht.1,fun v hv => ?_⟩
    let f := v.coeff d / p.coeff d
    have inside : v - f • p ∈ U := by
      refine ⟨S.sub_mem hv (S.smul_mem _ m),?_⟩
      change (v - f • p).coeff d = 0
      rw [coeff_sub,coeff_smul,smul_eq_mul,div_mul_cancel₀ _ u,sub_self]
    rw [← sub_sub]
    apply (w _ inside).trans
    rw [show q - a • p - (v - f • p) = q-v - ((q-v).coeff d / p.coeff d) • p by
      rw [coeff_sub,sub_div,sub_smul]
      unfold a f
      abel]
    exact g.projection u e _

omit g in
theorem degree_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (p : MvPolynomial J A) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ h => le_totalDegree (support_map_subset f p h)

theorem best [Finite J] (m : x ∈ fixedField k z) (a : x ∈ W) (d : ℕ) :
    ∃ p : MvPolynomial J V, p.totalDegree ≤ d ∧ ∀ q : MvPolynomial J k, q.totalDegree ≤ d →
      W.valuation (x - atVars V z p) ≤ W.valuation (x - aeval z q) := by
  obtain ⟨r,b,u,e⟩ := g.fraction m a
  let L := LinearMap.mulLeft k (MvPolynomial.map V.subtype b)
  let S := restrictTotalDegree J k d
  have t (v) : W.valuation (aeval z (MvPolynomial.map V.subtype r - L v)) =
      W.valuation (x - aeval z v) := by
    rw [LinearMap.mulLeft_apply,map_sub,map_mul,evaluate_map,evaluate_map,← e,
      mul_comm (atVars V z b),← sub_mul,map_mul,u,mul_one]
  obtain ⟨_,h,k⟩ := g.project_space (S.map L) (MvPolynomial.map V.subtype r)
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp h
  have best (q) (l : q ∈ S) : W.valuation (x - aeval z v) ≤ W.valuation (x - aeval z q) :=
    (t v).symm.le.trans ((k _ (Submodule.mem_map.mpr ⟨_,l,rfl⟩)).trans (t q).le)
  have mem : aeval z v ∈ W := by
    have b := best _ (S.zero_mem)
    rw [map_zero,sub_zero] at b
    have w := W.toSubring.sub_mem a ((W.valuation_le_one_iff _).mp
      (b.trans ((W.valuation_le_one_iff _).mpr a)))
    rwa [sub_sub_cancel] at w
  obtain ⟨q,rfl⟩ := g.polynomial mem
  have l := (mem_restrictTotalDegree _ _ _).mp hv
  rw [totalDegree,support_map_of_injective _ V.subtype_injective] at l
  refine ⟨q,l,fun u t => ?_⟩
  rw [← evaluate_map]
  exact best _ ((mem_restrictTotalDegree _ _ _).mpr t)

end Gauss

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
