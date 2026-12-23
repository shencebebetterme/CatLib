/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:32:14 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.IntegralTest
public import CatLib.HopfAlgebra.IntegralPairingFrobenius

/-! # The regular trace restricted to a left coideal subalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open Coalgebra HopfAlgebra WithConv IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "ε₀" => counit (R := k) (A := H)

variable [FiniteDimensional k H] [CharZero k]
local notation "T" => ofConv (regularCharacter k H)

/-- A nonzero counit forces a nonzero trace on a multiple in the
single-generated subalgebra. This part does not use the coideal condition. -/
theorem counit_zero_of_orthogonal {K : Subalgebra k H} {x : H} (hx : x ∈ K)
    (h : ∀ y ∈ K, (T) (y * x) = 0) : (ε₀) x = 0 := by
  let A := Algebra.adjoin k ({x} : Set H)
  have le : A ≤ K := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  let a : A := ⟨x, Algebra.self_mem_adjoin_singleton k x⟩
  let : IsArtinianRing A := isArtinian_of_tower k inferInstance
  obtain ⟨n,b,hb⟩ := IsArtinian.exists_pow_succ_smul_dvd a (1 : A)
  have p : a ^ n * (a * b) = a ^ n := by simpa [pow_succ,smul_eq_mul,mul_assoc] using hb
  have stable (m : ℕ) : a ^ n * (a * b) ^ m = a ^ n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,← mul_assoc,ih,p]
  let e := (a*b)^(n+1)
  have idem : e * e = e := by
    have w : e = a ^ n * (a * b ^ (n+1)) := by dsimp [e]; ring
    conv_lhs => lhs; rw [w]
    rw [mul_right_comm,show a ^ n * e = a ^ n from stable _,← w]
  have tr : (T) (e : H) = 0 := by
    have w : e = ((a*b)^n * b) * a := by dsimp [e]; ring
    rw [w]
    exact h _ (le ((a*b)^n * b).property)
  have idm : IsIdempotentElem (LinearMap.mulLeft k (e : H)) := by
    change LinearMap.mulLeft k (e : H) ∘ₗ LinearMap.mulLeft k (e : H) = _
    rw [← LinearMap.mulLeft_mul]
    exact congrArg (LinearMap.mulLeft k) (congrArg Subtype.val idem)
  have zero : e = 0 := by
    apply Subtype.ext
    simpa using DFunLike.congr_fun (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero idm tr) 1
  have z : a^n = 0 := by
    have r : a^n * e = a^n := stable _
    rwa [zero,mul_zero,eq_comm] at r
  have q : x ^ n = 0 := congrArg Subtype.val z
  exact eq_zero_of_pow_eq_zero (n := n) (by rw [← Bialgebra.counit_pow,q,map_zero])

variable [IsSemisimpleRing H]

theorem trace_integral : regularCharacter k H ∈ leftIntegrals (dualCounit k H) := by
  intro f
  apply WithConv.ext
  refine LinearMap.ext fun a => ?_
  exact (eval_leg f.ofConv (T) a).symm.trans
    (regular_leg (antipode_sq_eq_one k H) f.ofConv a)

theorem trace_switch (f : Dual k H) (x y : H) :
    (T) (y * leg f x) = (T) (leg (f ∘ₗ antipode k) y * x) := by
  have e := congrArg f (integral_switch k H trace_integral (ℛ k y) (ℛ k x))
  simp only [map_sum,map_smul,smul_eq_mul] at e
  rw [leg,leg,LinearMap.comp_apply,LinearMap.comp_apply,← (ℛ k x).eq,← (ℛ k y).eq]
  simp only [map_sum,slice_tmul,LinearMap.comp_apply,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]
  simpa only [mul_comm] using e.symm

theorem trace_nondegenerate {K : Subalgebra k H} (c : Stable K.toSubmodule)
    {x : H} (hx : x ∈ K) (h : ∀ y ∈ K, (T) (y * x) = 0) : x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  rw [← leg_counit f]
  apply counit_zero_of_orthogonal (K := K) (c _ hx f)
  intro y hy
  rw [trace_switch]
  exact h _ (c _ hy _)

/-- Orthogonal projection to K is a left K-module retraction. -/
theorem trace_retraction {K : Subalgebra k H} (c : Stable K.toSubmodule) :
    ∃ p : H →ₗ[k] H, (∀ x, p x ∈ K) ∧ p 1 = 1 ∧
      ∀ a ∈ K, ∀ x : H, p (a*x) = a * p x := by
  let i := K.val.toLinearMap
  let b := i.dualMap ∘ₗ form k H (regularCharacter k H)
  have bval (x : H) (y : K) : b x y = (T) (y.val * x) := rfl
  have inj : Function.Injective (b ∘ₗ i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    apply Subtype.ext
    refine trace_nondegenerate c x.property (fun y hy => ?_)
    exact DFunLike.congr_fun h (⟨y,hy⟩ : K)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := b ∘ₗ i) (Subspace.dual_finrank_eq (K := k) (V := K)).symm).mp inj
  let e := LinearEquiv.ofBijective _ ⟨inj,sur⟩
  let p := e.symm.toLinearMap ∘ₗ b
  have pair (x : H) (y : K) : (T) (y.val * i (p x)) = (T) (y.val * x) :=
    DFunLike.congr_fun (e.apply_symm_apply (b x)) y
  refine ⟨i ∘ₗ p,fun x => (p x).property,?_,?_⟩
  · exact congrArg i (e.symm_apply_apply (1 : K))
  intro a ha x
  have eq : p (a*x) = (⟨a,ha⟩ : K) * p x := by
    apply inj
    apply LinearMap.ext
    intro y
    change (T) (y.val * i (p (a*x))) = (T) (y.val * (a * i (p x)))
    rw [pair,← mul_assoc,← mul_assoc]
    exact (pair x (y * (⟨a,ha⟩ : K))).symm
  exact congrArg i eq

end CatLib.LeftCoideal
