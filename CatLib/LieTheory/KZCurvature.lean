/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:32:36 +08:00
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Curvature of the Knizhnik–Zamolodchikov connection -/

@[expose] public section
namespace CatLib.LieTheory.KZ

variable {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra ℂ L]

/-- The logarithmic coefficient in coordinate `i`. The residues `Ω` include
the common factor `κ⁻¹`. -/
noncomputable def coefficient {E : Type*} [AddCommGroup E] [Module ℂ E] (Ω : ι → ι → E)
    (z : ι → ℂ) (i : ι) : E :=
  ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ • Ω i j

private theorem three (a b c : L) (x y z : ℂ) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h : ⁅a + b, c⁆ = 0) (g : ⁅b, a + c⁆ = 0) :
    ⁅(x-y)⁻¹ • a, (y-z)⁻¹ • c⁆ + ⁅(x-z)⁻¹ • b, (y-x)⁻¹ • a⁆ +
      ⁅(x-z)⁻¹ • b, (y-z)⁻¹ • c⁆ = 0 := by
  rw [add_lie] at h
  rw [lie_add] at g
  simp only [smul_lie, lie_smul, eq_neg_of_add_eq_zero_left h,
    eq_neg_of_add_eq_zero_left g, smul_smul, smul_neg, ← neg_smul, ← add_smul]
  have e : (y-z)⁻¹ * -(x-y)⁻¹ + (y-x)⁻¹ * -(x-z)⁻¹ + (y-z)⁻¹ * (x-z)⁻¹ = 0 := by
    rw [← neg_sub x y]
    have := sub_ne_zero.mpr xy
    have := sub_ne_zero.mpr xz
    have := sub_ne_zero.mpr yz
    field_simp
    ring
  rw [e, zero_smul]

/-- The infinitesimal braid relations annihilate the commutator part of
the curvature. Terms with four distinct labels vanish separately, and the
three terms for each remaining label cancel by partial fractions. -/
theorem bracket_zero (Ω : ι → ι → L) (sym : ∀ i j, Ω i j = Ω j i)
    (disj : ∀ i j k l, i ≠ j → i ≠ l → k ≠ j → k ≠ l → ⁅Ω i k, Ω j l⁆ = 0)
    (braid : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⁅Ω i j + Ω i k, Ω j k⁆ = 0)
    (z : ι → ℂ) (hz : Function.Injective z) {i j : ι} (hij : i ≠ j) :
    ⁅coefficient Ω z i, coefficient Ω z j⁆ = 0 := by
  unfold coefficient
  rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.sum_erase_add _ (fun k => (z j - z k)⁻¹ • Ω j k)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), Finset.erase_right_comm (a := j) (b := i), sym j i]
  let s := (Finset.univ.erase i).erase j
  have ne {k : ι} (hk : k ∈ s) : i ≠ k ∧ j ≠ k :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm, (Finset.mem_erase.mp hk).1.symm⟩
  have diag : ⁅(z i-z j)⁻¹ • Ω i j, (z j-z i)⁻¹ • Ω i j⁆ = 0 := by
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  rw [add_lie, lie_add, lie_add, diag, add_zero,
    sum_lie, sum_lie, lie_sum, ← Finset.sum_add_distrib, add_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨hik,hjk⟩ := ne hk
  rw [lie_sum, Finset.sum_eq_single_of_mem k hk]
  · rw [add_comm _ (⁅(z i - z k)⁻¹ • Ω i k, (z j - z i)⁻¹ • Ω i j⁆), ← add_assoc]
    refine three _ _ _ _ _ _ (hz.ne hij) (hz.ne hik) (hz.ne hjk)
      (braid i j k hij hik hjk) ?_
    rw [← lie_skew, sym i j, braid j i k hij.symm hjk hik, neg_zero]
  · intro l hl h
    rw [smul_lie, lie_smul, disj i j k l hij (ne hl).1 hjk.symm h.symm, smul_zero, smul_zero]

section Derivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Off-diagonal partial derivative of a KZ coefficient at a configuration
of distinct points, varying the coordinate `j` alone. -/
theorem partial_coefficient (Ω : ι → ι → E) (z : ι → ℂ) (hz : Function.Injective z)
    {i j : ι} (hij : i ≠ j) :
    HasDerivAt (fun t => coefficient Ω (Function.update z j t) i)
      (((z i - z j) ^ 2)⁻¹ • Ω i j) (z j) := by
  let b := ∑ k ∈ (Finset.univ.erase i).erase j, (z i - z k)⁻¹ • Ω i k
  have eq : (fun t => coefficient Ω (Function.update z j t) i) =
      fun t => b + (z i - t)⁻¹ • Ω i j := by
    funext t
    unfold coefficient
    rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Function.update_of_ne hij, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [eq]
  have d := (HasDerivAt.const_sub (z i) (hasDerivAt_id' (z j))).inv (sub_ne_zero.mpr (hz.ne hij))
  simpa [one_div, Pi.inv_def] using HasDerivAt.const_add b (d.smul_const (Ω i j))

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The full coordinate curvature vanishes in a normed algebra of operators.
This uses actual derivatives, without assuming a horizontal section. -/
theorem curvature_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (Ω : ι → ι → A) (sym : ∀ i j, Ω i j = Ω j i)
    (disj : ∀ i j k l, i ≠ j → i ≠ l → k ≠ j → k ≠ l → ⁅Ω i k, Ω j l⁆ = 0)
    (braid : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⁅Ω i j + Ω i k, Ω j k⁆ = 0)
    (z : ι → ℂ) (hz : Function.Injective z) {i j : ι} (hij : i ≠ j) :
    deriv (fun t => coefficient Ω (Function.update z j t) i) (z j) -
      deriv (fun t => coefficient Ω (Function.update z i t) j) (z i) +
      ⁅coefficient Ω z i, coefficient Ω z j⁆ = 0 := by
  rw [(partial_coefficient Ω z hz hij).deriv, (partial_coefficient Ω z hz hij.symm).deriv,
    bracket_zero Ω sym disj braid z hz hij, sym j i, ← neg_sub (z i), neg_sq, sub_self, add_zero]

end Derivative

end CatLib.LieTheory.KZ
