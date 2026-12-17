/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:30:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralWeight

/-! # Reflection of an integral highest string

A vector killed by all raising divided powers at a single node has
nonnegative coordinate if it is nonzero. We deduce the lowering bound
from integrability, without assuming a nonvanishing quantum factorial.
The reflected endpoint is nonzero and raising traverses the string in
reverse order with coefficient one.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}

/-- Simple reflection in Dynkin coordinates. -/
def reflectedDegree (D : Datum k ι) (i : ι) (a : ι → ℤ) (j : ι) : ℤ :=
  a j - a i * D.A j i

@[simp] theorem reflectedDegree_self (i : ι) (a : ι → ℤ) :
    reflectedDegree D i a i = -a i := by rw [reflectedDegree, D.diag]; ring

@[simp] theorem reflectedDegree_twice (i : ι) (a : ι → ℤ) :
    reflectedDegree D i (reflectedDegree D i a) = a := by
  funext j
  rw [reflectedDegree, reflectedDegree_self, reflectedDegree]
  ring

/-- A highest vector for one rank-one subalgebra, with integral toral character. -/
structure HighestAt (X : WeightModule D) (i : ι) (a : ι → ℤ) (x : X.obj.V) : Prop
    extends X.IntegralWeight a x where
  killed (t : ℕ) : 0 < t → X.obj.ρ (dp D .pos i t) x = 0

/-- A lowest vector for one rank-one subalgebra, with integral toral character. -/
structure LowestAt (X : WeightModule D) (i : ι) (a : ι → ℤ) (x : X.obj.V) : Prop
    extends X.IntegralWeight a x where
  killed (t : ℕ) : 0 < t → X.obj.ρ (dp D .neg i t) x = 0

variable {X : WeightModule D} {i : ι} {a : ι → ℤ} {x : X.obj.V}

namespace HighestAt
variable (hx : X.HighestAt i a x)
include hx

theorem straighten {r t : ℕ} (ht : t ≤ r) :
    X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i r) x) =
      X.obj.ρ (dp D .neg i (r-t)) (X.obj.ρ (toralBinomial D i (t-r) t) x) := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening, min_eq_left ht, map_sum,
    LinearMap.sum_apply, sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self, dp_zero, mul_one, map_mul, Module.End.mul_apply,
      show 2*(t : ℤ)-t-r = t-r by omega]
  · intro j hj hj'
    rw [mem_range] at hj
    rw [map_mul, Module.End.mul_apply, hx.killed _ (by omega), map_zero]

theorem raise_past {r t : ℕ} (ht : r < t) :
    X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i r) x) = 0 := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening, min_eq_right ht.le, map_sum,
    LinearMap.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rw [map_mul, Module.End.mul_apply, hx.killed _ (by omega), map_zero]

theorem diagonal (t : ℕ) :
    X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i t) x) =
      X.obj.ρ (toralBinomial D i 0 t) x := by
  rw [hx.straighten le_rfl, Nat.sub_self, sub_self, dp_zero, map_one, Module.End.one_apply]

/-- The support of the unshifted binomial action is bounded by integrability. -/
private theorem binomial_max (hne : x ≠ 0) :
    ∃ r : ℕ, X.obj.ρ (toralBinomial D i 0 r) x ≠ 0 ∧
      ∀ t > r, X.obj.ρ (toralBinomial D i 0 t) x = 0 := by
  classical
  obtain ⟨m,hm⟩ := X.p.integrable i
  let s := (range (m+1)).filter (fun t => X.obj.ρ (toralBinomial D i 0 t) x ≠ 0)
  have hs : s.Nonempty := ⟨0, by simp [s,hne]⟩
  have e := mem_filter.mp (show s.max' hs ∈ s from max'_mem s hs)
  refine ⟨s.max' hs,e.2,?_⟩
  intro t ht
  by_cases he : m < t
  · rw [← hx.diagonal, hm t he .neg, LinearMap.zero_apply, map_zero]
  by_contra hn
  exact ht.not_ge (le_max' s t (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))

/-- Increasing the toral shift by one increases the largest nonzero order
by one. The leading coefficient is the action of an invertible torus. -/
private theorem shifted_max (hne : x ≠ 0) :
    ∃ r : ℕ, ∀ c : ℕ, X.obj.ρ (toralBinomial D i c (r+c)) x ≠ 0 ∧
      ∀ t > r+c, X.obj.ρ (toralBinomial D i c t) x = 0 := by
  obtain ⟨r,hr,hr'⟩ := hx.binomial_max hne
  refine ⟨r,fun c => ?_⟩
  induction c with
  | zero => simpa using And.intro hr hr'
  | succ c ih =>
    rw [Nat.cast_succ, ← add_assoc]
    constructor
    · rw [toralBinomial_step, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        ih.2 _ (Nat.lt_succ_self _), smul_zero, zero_add, map_smul, LinearMap.smul_apply,
        map_mul, Module.End.mul_apply]
      apply smul_ne_zero (Units.ne_zero _)
      intro hz
      have e := congrArg (X.obj.ρ (specialize D (torus D i))) hz
      rw [← Module.End.mul_apply, ← map_mul, show specialize D (torus D i) *
          specialize D (torusInv D i) = 1 from (generator_relations D).inv_right i,
        map_one, Module.End.one_apply, map_zero] at e
      exact ih.1 e
    · rintro (_|t) ht
      · omega
      rw [toralBinomial_step, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        ih.2 _ (by omega), smul_zero, zero_add, map_smul, LinearMap.smul_apply,
        map_mul, Module.End.mul_apply, ih.2 _ (by omega), map_zero, smul_zero]

theorem nonneg (hne : x ≠ 0) : 0 ≤ a i := by
  by_contra! h
  obtain ⟨r,hr⟩ := hx.shifted_max hne
  let c := (-a i).toNat
  have e : (c : ℤ) = -a i := by simp [c,h.le]
  have e' := (hr c).1
  rw [e, show r+c = (r+c-1)+1 by omega, hx.normalized] at e'
  exact e' rfl

variable {m : ℕ} (hm : a i = (m : ℤ))
include hm

/-- Raising on a string is given by the symmetric Gaussian coefficients. -/
theorem raise {r t : ℕ} (hr : r ≤ m) (ht : t ≤ r) :
    X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i r) x) =
      quantumChoose (D.param i) (m-r+t) t • X.obj.ρ (dp D .neg i (r-t)) x := by
  rw [hx.straighten ht, hx.binomial i _ (m-r+t) _ (by omega), map_smul]

/-- No divided lowering can pass the reflected endpoint. -/
theorem lower_zero (r : ℕ) (hr : m < r) : X.obj.ρ (dp D .neg i r) x = 0 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_contra hn
    have hy : X.HighestAt i (a + displacement D .neg i r) (X.obj.ρ (dp D .neg i r) x) := by
      refine ⟨hx.shift .neg i r, ?_⟩
      intro t ht
      by_cases e : r < t
      · exact hx.raise_past e
      rw [hx.straighten (le_of_not_gt e)]
      by_cases he : r ≤ m+t
      · rw [hx.binomial i _ (m+t-r) _ (by omega), quantumChoose_eq_zero _ (by omega),
          zero_smul, map_zero]
      rw [← Module.End.mul_apply, ← map_mul, dp_mul_toralBinomial, map_mul,
        Module.End.mul_apply, ih (r-t) (by omega) (by omega), map_zero]
    have := hy.nonneg hn
    simp only [Pi.add_apply, displacement, D.diag] at this
    omega

/-- The reverse string has exactly the same vectors, including singular orders. -/
theorem reverse {t : ℕ} (ht : t ≤ m) :
    X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i m) x) =
      X.obj.ρ (dp D .neg i (m-t)) x := by
  rw [hx.raise hm le_rfl ht, Nat.sub_self, zero_add, quantumChoose_self, one_smul]

theorem recover : X.obj.ρ (dp D .pos i m) (X.obj.ρ (dp D .neg i m) x) = x := by
  rw [hx.reverse hm le_rfl, Nat.sub_self, dp_zero, map_one, Module.End.one_apply]

theorem reflected_ne_zero (hne : x ≠ 0) : X.obj.ρ (dp D .neg i m) x ≠ 0 := by
  intro h
  exact hne ((hx.recover hm).symm.trans (by rw [h, map_zero]))

theorem reflected :
    X.LowestAt i (reflectedDegree D i a) (X.obj.ρ (dp D .neg i m) x) := by
  have e : reflectedDegree D i a = a + displacement D .neg i m := by
    funext j
    simp [reflectedDegree, hm, displacement, sub_eq_add_neg]
  rw [e]
  refine ⟨hx.shift .neg i m, ?_⟩
  intro t ht
  rw [← Module.End.mul_apply, ← map_mul, dp_mul, map_smul, LinearMap.smul_apply,
    hx.lower_zero hm _ (by omega), smul_zero]

end HighestAt
end CatLib.QuantumGroup.Lusztig.WeightModule
