/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:51:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompositeValuation
public import CatLib.FusionCategory.Frobenius.OrdersAtInfinity

/-! # Growth bounds detected on refinements of the vertical valuation -/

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

open ValuedDescent

def Moderate (V : ValuationSubring k) (W : ValuationSubring N) (z : J → N) (d : ℕ) (x : N) : Prop :=
  ∀ U : ValuationSubring N, (∀ a, scalar V N a ∈ U) →
    (∀ a, W.valuation a < 1 → a ∈ U) → ∀ r : N, W.valuation r = 1 →
    1 ≤ U.valuation r → (∀ i, U.valuation (z i) ≤ U.valuation r) →
      U.valuation x ≤ U.valuation r ^ d

theorem residue_compare (U : ValuationSubring (ResidueField W)) (x r : W) (e : IsUnit r) :
    (refineAt W U).valuation x.val ≤ (refineAt W U).valuation r.val ↔
      U.valuation (residue W x) ≤ U.valuation (residue W r) := by
  let f := x*(e.unit⁻¹).val
  have t : f*r = x := by
    rw [show f = x * (e.unit⁻¹).val from rfl,mul_assoc,show (e.unit⁻¹).val * r = 1 from e.unit.inv_val,mul_one]
  have n : r.val ≠ 0 := fun h => e.ne_zero (Subtype.ext h)
  have s : residue W r ≠ 0 := (e.map _).ne_zero
  have a : x.val / r.val = f.val := (div_eq_iff n).mpr (congrArg Subtype.val t.symm)
  have b : residue W x / residue W r = residue W f := (div_eq_iff s).mpr (by rw [← map_mul,t])
  have h := (refineAt_mem W U f)
  rw [← a,← b,← ValuationSubring.valuation_le_one_iff,← U.valuation_le_one_iff,
    map_div₀,map_div₀,div_le_iff₀ ((refineAt W U).valuation.pos_iff.mpr n),
    div_le_iff₀ (U.valuation.pos_iff.mpr s),one_mul,one_mul] at h
  exact h

variable {d : ℕ} (g : Gauss V W z)
include g

theorem Moderate.residual (m : x ∈ W) (v : Moderate V W z d x) :
    let _ := g.above.embed.toAlgebra
    Growth (ResidueField V) (atResidue g.vars) d (residue W ⟨_,m⟩) := by
  intro _ U s r l p
  obtain ⟨r,rfl⟩ := residue_surjective r
  have u : IsUnit r := (residue_ne_zero_iff_isUnit r).mp
    (U.valuation.pos_iff.mp (zero_lt_one.trans_le l))
  have b : 1 ≤ (refineAt W U).valuation r.val := by
    simpa using (residue_compare U 1 r u).mpr (by simpa)
  have h (a) : scalar V N a ∈ refineAt W U := by
    apply (refineAt_mem W U (g.above.i a)).mpr
    rw [← g.above.embed_spec]
    exact s _
  have e := v _ h (fun _ => small_refineAt W U) _ ((W.valuation_eq_one_iff _).mp u)
    b (fun j => (residue_compare U ⟨_,g.vars j⟩ _ u).mpr (p j))
  have a := (residue_compare U ⟨_,m⟩ _ (u.pow d)).mp (by simpa)
  rwa [map_pow,map_pow] at a

omit g in
theorem lift_degree (V : ValuationSubring k) (f : MvPolynomial J (ResidueField V)) :
    ∃ a : MvPolynomial J V, a.totalDegree ≤ f.totalDegree ∧ MvPolynomial.map (residue V) a = f := by
  choose c e using (residue_surjective : Surjective (residue V))
  refine ⟨∑ s ∈ f.support, monomial s (c (f.coeff s)),?_,?_⟩
  · apply (mem_restrictTotalDegree _ _ _).mp
    exact Submodule.sum_mem _ fun s m => (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_monomial_le s _).trans (le_totalDegree m))
  simp_rw [map_sum,map_monomial,e,support_sum_monomial_coeff]

theorem Gauss.residual (m : x ∈ W) (q : x ∈ fixedField k z) :
    let _ := g.above.embed.toAlgebra
    residue W ⟨_,m⟩ ∈ fixedField (ResidueField V) (atResidue g.vars) := by
  intro _
  obtain ⟨a,b,v,t⟩ := g.fraction q m
  have u : residue W (g.above.values g.vars b) ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit,W.valuation_eq_one_iff]
    exact (congrArg W.valuation (g.above.val g.vars b)).trans v
  have e : (⟨x,m⟩ : W) * g.above.values g.vars b = g.above.values g.vars a := by
    apply W.subtype_injective
    rw [map_mul,g.above.val,g.above.val]
    exact t
  have r := congrArg (residue W) e
  rw [map_mul,← eq_div_iff u,g.above.reduced,g.above.reduced] at r
  rw [r]
  exact (fixedField (ResidueField V) _).div_mem (Infinitesimal.poly_mem _ _ _)
    (Infinitesimal.poly_mem _ _ _)

theorem Moderate.lift [Nonempty J] (m : x ∈ W) (q : x ∈ fixedField k z)
    (h : Moderate V W z d x) :
    ∃ a : MvPolynomial J V, a.totalDegree ≤ d ∧ W.valuation (x - atVars V z a) < 1 := by
  let _ := g.above.embed.toAlgebra
  obtain ⟨f,e,r⟩ := Growth.polynomial ((g.above.gauss_iff g.vars).mp g)
    (g.residual m q) (h.residual g m)
  obtain ⟨u,a,p⟩ := lift_degree V f
  refine ⟨u,a.trans e,?_⟩
  rw [← p,← g.above.reduced,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
    W.valuation_lt_one_iff] at r
  rw [← g.above.val]
  exact r

theorem Gauss.approximation [Nonempty J] [Finite J] {r : N} (n : r ≠ 0)
    (m : x ∈ W) (q : x ∈ fixedField k z)
    (growth : ∀ p : MvPolynomial J V, p.totalDegree ≤ d → ∀ c : k,
      W.valuation (x-atVars V z p) = W.valuation (algebraMap k N c) →
      W.valuation r ≤ W.valuation (algebraMap k N c) →
      Moderate V W z d ((x-atVars V z p) / algebraMap k N c)) :
    ∃ p : MvPolynomial J V, p.totalDegree ≤ d ∧ W.valuation (x-atVars V z p) < W.valuation r := by
  obtain ⟨p,a,e⟩ := g.best q m d
  refine ⟨p,a,?_⟩
  have inside : x-atVars V z p ∈ fixedField k z := by
    rw [← evaluate_map]
    exact (fixedField k z).sub_mem q (Infinitesimal.poly_mem _ _ _)
  obtain ⟨c,v⟩ := g.size inside
  rw [v]
  by_contra! b
  have s := (W.valuation.pos_iff.mpr n).trans_le b
  have w : (x-atVars V z p) / algebraMap k N c ∈ W := by
    rw [← W.valuation_le_one_iff,map_div₀,v,div_self s.ne']
  obtain ⟨u,t,l⟩ := Moderate.lift g w
    ((fixedField k z).div_mem inside ((fixedField k z).algebraMap_mem c)) (growth p a c v b)
  let y := MvPolynomial.map V.subtype p + c • MvPolynomial.map V.subtype u
  have size : y.totalDegree ≤ d := (totalDegree_add _ _).trans
    (max_le ((degree_map _ _).trans a) ((totalDegree_smul_le _ _).trans ((degree_map _ _).trans t)))
  apply (e y size).not_gt
  unfold y
  rw [v,map_add,map_smul,Algebra.smul_def,evaluate_map,evaluate_map,← sub_sub]
  have h := mul_lt_mul_of_pos_left l s
  rw [mul_one,← map_mul,mul_sub,mul_div_cancel₀ _ (W.valuation.pos_iff.mp s)] at h
  exact h

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
