/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:52:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualGrowth

/-! # Uniform degree bounds on all charts for integral functions -/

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

variable {u : N} {d : ℕ}

theorem degree_bound (m : u ∈ D) (c : ∀ a, scalar V N a ∈ D) (h : ∀ j, z j * u ∈ D)
    (p : MvPolynomial J V) (a : p.totalDegree ≤ d) : atVars V z p * u^d ∈ D := by
  rw [← support_sum_monomial_coeff p,map_sum,Finset.sum_mul]
  apply D.sum_mem
  intro i t
  have r := (le_totalDegree t).trans a
  rw [atVars,eval₂Hom_monomial,← Nat.add_sub_of_le r,pow_add,← mul_assoc]
  refine D.mul_mem ?_ (D.pow_mem m _)
  have w : (∏ j ∈ i.support, (z j*u)^i j) ∈ D :=
    D.prod_mem fun j _ => D.pow_mem (h j) _
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at w
  rw [mul_assoc]
  exact D.mul_mem (c _) w

theorem saturated (p : Parameters (scalar V N) z D b) (g : Gauss V W z)
    (le : D ≤ W.toSubring) (m : x ∈ D) {c : k}
    (v : x / algebraMap k N c ∈ W) : x / algebraMap k N c ∈ D := by
  obtain ⟨a,_,t⟩ := p.unit
  obtain ⟨n,f,h⟩ := t.clear _ m
  have e : a.val ^ n * (x / algebraMap k N c) = aeval z (C c⁻¹ * MvPolynomial.map V.subtype f) := by
    rw [← mul_div_assoc,← h,map_mul,aeval_C,map_inv₀,evaluate_map,div_eq_inv_mul]
    rfl
  have u := W.toSubring.mul_mem (W.pow_mem (le (t.le t.mem)) n) v
  rw [e] at u
  obtain ⟨r,l⟩ := g.polynomial u
  rw [← l,evaluate_map] at e
  have s := D.mul_mem (D.pow_mem t.inv n) (p.le (show atVars V z r ∈ poly (scalar V N) z from
    ⟨_,rfl⟩))
  rwa [← e,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul] at s

section
open Polynomial hiding map

theorem integral_of_scaled {p : Polynomial N} (hp : p.Monic) (root : p.eval x = 0)
    (a : ∀ i ∈ p.support, p.coeff i * u ∈ D) (m : u ∈ D) : u*x ∈ integralRing D := by
  have r : p.scaleRoots u ∈ Polynomial.lifts D.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    suffices (p.scaleRoots u).coeff i ∈ D from ⟨⟨_,this⟩,rfl⟩
    rw [Polynomial.coeff_scaleRoots]
    by_cases t : i ∈ p.support
    · by_cases e : i = p.natDegree
      · rw [e,Polynomial.coeff_natDegree,hp.leadingCoeff,tsub_self,pow_zero,one_mul]
        exact D.one_mem
      have w := (Polynomial.le_natDegree_of_mem_supp _ t).lt_of_ne e
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt w).ne'
      rw [hk,pow_succ',← mul_assoc]
      exact D.mul_mem (a i t) (D.pow_mem m _)
    rw [Polynomial.notMem_support_iff.mp t,zero_mul]
    exact D.zero_mem
  obtain ⟨q,e,_,monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic r
    ((Polynomial.monic_scaleRoots_iff _).mpr hp)
  refine ⟨q,monic,?_⟩
  change q.eval₂ D.subtype _ = 0
  rw [← Polynomial.eval_map,e,← Polynomial.eval₂_id]
  exact Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id N) (by rw [Polynomial.eval₂_id]; exact root)

theorem integral_degree (h : x ∈ integralRing (poly (scalar V N) z)) :
    ∃ d : ℕ, ∀ (D : Subring N) (u : N), u ∈ D → (∀ a, scalar V N a ∈ D) →
      (∀ j, z j * u ∈ D) → u ^ d * x ∈ integralRing D := by
  let P := poly (scalar V N) z
  obtain ⟨f,l,t⟩ := (show IsIntegral P x from h)
  let p := f.map P.subtype
  have r : p.eval x = 0 := by unfold p; rw [Polynomial.eval_map]; exact t
  have e (j) : ∃ q, atVars V z q = p.coeff j := by
    unfold p
    rw [Polynomial.coeff_map]
    exact (f.coeff j).2
  choose q a using e
  let d := p.support.sup (fun i => (q i).totalDegree)
  refine ⟨d,fun D u m c b => integral_of_scaled (l.map P.subtype) r ?_ (D.pow_mem m _)⟩
  intro i v
  rw [← a]
  exact degree_bound m c b _ (Finset.le_sup (f := fun j => (q j).totalDegree) v)

end

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
