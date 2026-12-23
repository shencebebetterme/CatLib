/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:18:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeCyclic
public import CatLib.HopfAlgebra.Quantum.MinusculePair
public import CatLib.HopfAlgebra.Quantum.Antipode

/-! # The invariant form of a minuscule orbit stable under negation -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Module HopfAlgebra
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem invariant_of_generators {ι k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {D : Datum k ι} (ρ : U D →ₐ[k] End k V) (b : V →ₗ[k] V →ₗ[k] k)
    (h : ∀ i x y, b (ρ (gen D i) x) y = b x (ρ (antipodeValue D i) y))
    (a : U D) (x y : V) : b (ρ a x) y = b x (ρ (antipode k a) y) := by
  have ha : a ∈ Algebra.adjoin k (Set.range (gen D)) := by rw [adjoin_range_gen]; trivial
  induction ha using Algebra.adjoin_induction generalizing x y with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; rw [antipode_gen,h]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one,antipode_one]
  | add a c _ _ p q => simp [p,q]
  | mul a c _ _ p q => rw [antipode_mul_antidistrib,map_mul,map_mul,End.mul_apply,End.mul_apply,p,q]

namespace MinusculeOrbit
section
variable {ι Ω k : Type*} [Field k] [Fintype Ω] (D : Datum k ι) (o : MinusculeOrbit D.A Ω)
local notation "B" => Pi.basisFun k Ω
local notation "ρ" => o.action D

theorem diagonal_at (i : ι) (q : kˣ) (x : Ω → k) (a : Ω) :
    o.diagonal D i q x a = weight q (o.label a i)*x a := by
  rw [← (B).sum_repr x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,diagonal_basis,
    smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases e : a = b
  · subst b; ring
  simp [Pi.basisFun_apply,Pi.single_eq_of_ne e]

variable (s : Ω → Ω) (opp : ∀ a, o.label (s a) = -o.label a)
    (c : Ω → k) (up : ∀ i a, o.label a i = -1 → c (o.reflect i a) = -(D.param i:k)*c a)

def pairing : (Ω → k) →ₗ[k] (Ω → k) →ₗ[k] k :=
  (B).constr k fun a => c a • LinearMap.proj (s a)

theorem pairing_basis (a : Ω) (y : Ω → k) :
    pairing s c (B a) y = c a * y (s a) := by
  rw [pairing,Basis.constr_basis]; rfl

theorem pairing_nondegenerate (hc : ∀ a, c a ≠ 0) (inj : Function.Injective s)
    (x : Ω → k) (nz : x ≠ 0) : ∃ y, pairing s c x y ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
  refine ⟨B (s a),?_⟩
  rw [← (B).sum_repr x,map_sum,LinearMap.sum_apply,Finset.sum_eq_single a]
  · simp only [map_smul,LinearMap.smul_apply,pairing_basis]
    simp [Pi.basisFun_apply,hc,show x a ≠ 0 from ha]
  · intro b _ ne
    simp only [map_smul,LinearMap.smul_apply,pairing_basis]
    simp [Pi.basisFun_apply,Pi.single_eq_of_ne (inj.ne ne)]
  simp

include opp up in
theorem pairing_invariant (z : U D) (x y : Ω → k) :
    pairing s c (ρ z x) y = pairing s c x (ρ (antipode k z) y) := by
  apply invariant_of_generators
  intro g v w
  rw [← (B).sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  have ref (i : ι) : o.reflect i (s a) = s (o.reflect i a) := by
    apply o.label.injective
    funext j
    rw [coord,opp,opp,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,coord]
    ring
  rw [action_gen,pairing_basis]
  cases g with
  | K i =>
    simp only [generator,antipodeValue,Kinv,action_gen,diagonal_basis,map_smul,
      LinearMap.smul_apply,pairing_basis,diagonal_at,opp,Pi.neg_apply,weight_inv,
      neg_neg,smul_eq_mul]
    ring
  | Kinv i =>
    simp only [generator,antipodeValue,K,action_gen,diagonal_basis,map_smul,
      LinearMap.smul_apply,pairing_basis,diagonal_at,opp,Pi.neg_apply,weight_inv,smul_eq_mul]
    ring
  | E i =>
    simp only [generator,antipodeValue,E,Kinv,map_neg,map_mul,LinearMap.neg_apply,End.mul_apply,
      action_gen,step_basis,Pi.neg_apply,step_at,opp,neg_inj]
    by_cases h : o.label a i = -1
    · simp only [h,ite_true,pairing_basis,up i a h,diagonal_at,coord_self,opp,Pi.neg_apply,ref]
      simp [weight_eq]
      ring
    simp [h]
  | F i =>
    simp only [generator,antipodeValue,F,K,map_neg,map_mul,LinearMap.neg_apply,End.mul_apply,
      action_gen,step_basis,Pi.neg_apply,step_at,diagonal_at,opp,neg_inj]
    by_cases h : o.label a i = 1
    · have e := up i (o.reflect i a) (by rw [coord_self,h])
      rw [reflect_twice] at e
      simp only [h,ite_true,pairing_basis,ref]
      simp [weight_eq]
      rw [e]
      field_simp
    simp [h]

end

/-- A connected orbit stable under negation gives a self-dual module. -/
theorem exists_invariant {ι Ω k : Type} [Field k] [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (D : Datum k ι) (o : MinusculeOrbit D.A Ω) (hA : D.A.det ≠ 0) (a : Ω)
    (connected : ∀ p : Ω → Prop, p a → (∀ i b, p b → p (o.reflect i b)) → ∀ b, p b)
    (s : Ω → Ω) (opp : ∀ b, o.label (s b) = -o.label b) :
    ∃ f : (Ω → k) →ₗ[k] (Ω → k) →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, f x y ≠ 0) ∧
      ∀ z x y, f (o.action D z x) y = f x (o.action D (antipode k z) y) := by
  obtain ⟨c,start,up⟩ := Pair.coefficients D o hA a
  refine ⟨pairing s c,pairing_nondegenerate s c ?_ ?_,pairing_invariant D o s opp c up⟩
  · apply connected (fun b => c b ≠ 0) (by simp [start])
    intro i b hb
    have := o.bound b i
    rcases show o.label b i = -1 ∨ o.label b i = 0 ∨ o.label b i = 1 by omega with h|h|h
    · rw [up i b h]; exact mul_ne_zero (neg_ne_zero.mpr (D.param i).ne_zero) hb
    · have e : o.reflect i b = b := by
        apply o.label.injective
        funext j
        simp [o.coord,h]
      rwa [e]
    have e := up i (o.reflect i b) (by rw [coord_self,h])
    rw [reflect_twice] at e
    intro z
    exact hb (by rw [e,z,mul_zero])
  intro b d e
  apply o.label.injective
  simpa only [opp,neg_inj] using congrArg o.label e

end MinusculeOrbit
end CatLib.QuantumGroup
