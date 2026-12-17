/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:45:15 +08:00
-/
module

public import CatLib.TensorCategory.FiniteTensor
public import CatLib.HopfAlgebra.Primitive.Operations
public import CatLib.HopfAlgebra.AntipodeInvolutive
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Integrals of a Taft algebra (EGNO 5.5.6, 6.5.4)

The integral computation only uses the augmented algebra. We derive linear
independence of the normal monomials from the dimension in Example 5.5.6.
Left multiplication by `g` distinguishes the two integral lines.
-/

@[expose] public section
noncomputable section
namespace CatLib

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ} {q : k}

/-- Generators of the augmented algebra in EGNO 5.5.6. The coproduct of the
Taft Hopf algebra is not needed to recognize the integrals. -/
structure TaftGenerators (ε : A →ₐ[k] k) (n : ℕ) (q : k) where
  g : A
  x : A
  two_le : 2 ≤ n
  primitive : IsPrimitiveRoot q n
  pow_g : g ^ n = 1
  pow_x : x ^ n = 0
  comm : g * x = q • (x * g)
  counit_g : ε g = 1
  generate : Algebra.adjoin k ({g, x} : Set A) = ⊤
  dim : Module.finrank k A = n ^ 2

namespace TaftGenerators

variable {ε : A →ₐ[k] k} (T : TaftGenerators ε n q)

theorem counit_x : ε T.x = 0 := by
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← map_pow, T.pow_x, map_zero]

theorem pow_g_mul_x (i : ℕ) : T.g ^ i * T.x = q ^ i • (T.x * T.g ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, T.comm, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, ← pow_succ']

theorem pow_g_mul_pow_x (i j : ℕ) :
    T.g ^ i * T.x ^ j = (q ^ i) ^ j • (T.x ^ j * T.g ^ i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ T.x, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, T.pow_g_mul_x,
      mul_smul_comm, ← mul_assoc, smul_smul, ← pow_succ]

/-- Normal form: all powers of the nilpotent generator precede powers of
the grouplike generator. -/
def monomial (ij : Fin n × Fin n) : A := T.x ^ ij.1.val * T.g ^ ij.2.val

theorem span_monomial : Submodule.span k (Set.range T.monomial) = ⊤ := by
  let S := Submodule.span k (Set.range T.monomial)
  have hn := T.two_le
  have mem (i j : ℕ) (hi : i < n) (hj : j < n) : T.x ^ i * T.g ^ j ∈ S :=
    Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  have step (a : A) (ha : a ∈ ({T.g, T.x} : Set A)) (z : A) (hz : z ∈ S) : z * a ∈ S := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hz
      change T.x ^ i.val * T.g ^ j.val * a ∈ S
      rcases ha with rfl | ha
      · rw [mul_assoc, ← pow_succ]
        by_cases h : j.val + 1 = n
        · rw [h, T.pow_g, mul_one]
          simpa using mem i.val 0 i.isLt (by omega)
        · exact mem _ _ i.isLt (by omega)
      · obtain rfl : a = T.x := ha
        rw [mul_assoc, T.pow_g_mul_x, mul_smul_comm, ← mul_assoc, ← pow_succ]
        apply S.smul_mem
        by_cases h : i.val + 1 = n
        · rw [h, T.pow_x, zero_mul]
          exact S.zero_mem
        · exact mem _ _ (by omega) j.isLt
    | zero => simp
    | add z w _ _ hz hw => rw [add_mul]; exact S.add_mem hz hw
    | smul r z _ hz => rw [smul_mul_assoc]; exact S.smul_mem r hz
  have stable (a : A) (ha : a ∈ Algebra.adjoin k ({T.g, T.x} : Set A)) :
      ∀ z ∈ S, z * a ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact step a ha
    | algebraMap r =>
      intro z hz
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact S.smul_mem r hz
    | add a b _ _ ha hb =>
      intro z hz
      rw [mul_add]
      exact S.add_mem (ha z hz) (hb z hz)
    | mul a b _ _ ha hb =>
      intro z hz
      rw [← mul_assoc]
      exact hb _ (ha z hz)
  apply top_unique
  intro a ha
  have one : (1 : A) ∈ S := by simpa using mem 0 0 (by omega) (by omega)
  simpa using stable a (by rw [T.generate]; exact ha) 1 one

theorem linearIndependent_monomial : LinearIndependent k T.monomial :=
  linearIndependent_of_top_le_span_of_card_eq_finrank T.span_monomial.ge
    (by simp [T.dim, pow_two])

/-- The sum of the powers of the grouplike generator. -/
def norm : A := ∑ i ∈ Finset.range n, T.g ^ i

theorem g_mul_norm : T.g * T.norm = T.norm := by
  have h := mul_geom_sum T.g n
  rw [T.pow_g, sub_self, sub_mul, one_mul, sub_eq_zero] at h
  exact h

theorem norm_mul_g : T.norm * T.g = T.norm := by
  have h := geom_sum_mul T.g n
  rw [T.pow_g, sub_self, mul_sub, mul_one, sub_eq_zero] at h
  exact h

/-- The left integral of Example 6.5.4. -/
def leftIntegral : A := T.norm * T.x ^ (n - 1)

/-- The right integral of Example 6.5.4. -/
def rightIntegral : A := T.x ^ (n - 1) * T.norm

theorem leftIntegral_mem : T.leftIntegral ∈ leftIntegrals ε := by
  intro a
  have ha : a ∈ Algebra.adjoin k ({T.g, T.x} : Set A) := by rw [T.generate]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · rw [T.counit_g, one_smul, leftIntegral, ← mul_assoc, T.g_mul_norm]
    · obtain rfl : a = T.x := ha
      rw [T.counit_x, zero_smul, leftIntegral, norm, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hn := T.two_le
      rw [T.pow_g_mul_pow_x, mul_smul_comm, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (by omega), T.pow_x, zero_mul, smul_zero]
  | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_self_apply, Algebra.smul_def]
  | add a b _ _ ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | mul a b _ _ ha hb => rw [mul_assoc, hb, mul_smul_comm, ha, smul_smul, mul_comm, map_mul]

theorem rightIntegral_mem : T.rightIntegral ∈ rightIntegrals ε := by
  intro a
  have ha : a ∈ Algebra.adjoin k ({T.g, T.x} : Set A) := by rw [T.generate]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · rw [T.counit_g, one_smul, rightIntegral, mul_assoc, T.norm_mul_g]
    · obtain rfl : a = T.x := ha
      rw [T.counit_x, zero_smul, rightIntegral, norm, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      have hn := T.two_le
      rw [mul_assoc, T.pow_g_mul_x, mul_smul_comm, ← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (by omega), T.pow_x, zero_mul, smul_zero]
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply, Algebra.smul_def, Algebra.commutes]
  | add a b _ _ ha hb => rw [mul_add, ha, hb, map_add, add_smul]
  | mul a b _ _ ha hb => rw [← mul_assoc, ha, smul_mul_assoc, hb, smul_smul, map_mul]

private theorem top_row_ne_zero (f : ℕ → k) (hf : f 0 = 1) :
    ∑ i ∈ Finset.range n, f i • (T.x ^ (n - 1) * T.g ^ i) ≠ 0 := by
  have hn := T.two_le
  let m : Fin n := ⟨n - 1, by omega⟩
  have h := T.linearIndependent_monomial.comp (fun i : Fin n => (m, i))
    (fun _ _ e => congrArg Prod.snd e)
  intro hz
  rw [← Fin.sum_univ_eq_sum_range] at hz
  have h0 := Fintype.linearIndependent_iff.mp h (fun i => f i.val) hz ⟨0, by omega⟩
  exact one_ne_zero (hf.symm.trans h0)

theorem leftIntegral_ne_zero : T.leftIntegral ≠ 0 := by
  simp only [leftIntegral, norm, Finset.sum_mul, T.pow_g_mul_pow_x]
  exact T.top_row_ne_zero (fun i => (q ^ i) ^ (n - 1)) (by simp)

theorem rightIntegral_ne_zero : T.rightIntegral ≠ 0 := by
  simpa [rightIntegral, norm, Finset.mul_sum] using
    T.top_row_ne_zero (fun _ => 1) rfl

theorem g_mul_rightIntegral : T.g * T.rightIntegral = q ^ (n - 1) • T.rightIntegral := by
  have h := T.pow_g_mul_pow_x 1 (n - 1)
  rw [pow_one, pow_one] at h
  rw [rightIntegral, ← mul_assoc, h, smul_mul_assoc, mul_assoc, T.g_mul_norm]

theorem rightIntegral_not_mem : T.rightIntegral ∉ leftIntegrals ε := by
  intro h
  have he := (T.g_mul_rightIntegral.symm.trans (h T.g))
  rw [T.counit_g] at he
  have hn := T.two_le
  exact T.primitive.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    (smul_left_injective k T.rightIntegral_ne_zero he)

/-- EGNO 6.5.4. The two displayed integrals are nonzero and nonproportional. -/
theorem integrals :
    T.leftIntegral ∈ leftIntegrals ε ∧ T.rightIntegral ∈ rightIntegrals ε ∧
    T.leftIntegral ≠ 0 ∧ T.rightIntegral ≠ 0 ∧ ∀ c : k, T.rightIntegral ≠ c • T.leftIntegral := by
  refine ⟨T.leftIntegral_mem, T.rightIntegral_mem, T.leftIntegral_ne_zero,
    T.rightIntegral_ne_zero, ?_⟩
  intro c hc
  exact T.rightIntegral_not_mem (hc.symm ▸ (leftIntegrals ε).smul_mem c T.leftIntegral_mem)

theorem x_ne_zero : T.x ≠ 0 := by
  have hn := T.two_le
  simpa [monomial] using
    T.linearIndependent_monomial.ne_zero (⟨1, by omega⟩, ⟨0, by omega⟩)

theorem not_commute : ¬ Commute T.g T.x := by
  have hn := T.two_le
  have h : T.x * T.g ≠ 0 := by
    simpa [monomial] using
      T.linearIndependent_monomial.ne_zero (⟨1, by omega⟩, ⟨1, by omega⟩)
  intro c
  exact T.primitive.ne_one hn (smul_left_injective k h
    (T.comm.symm.trans (c.eq.trans (one_smul k _).symm)))

/-- The skew primitive cannot be a scalar multiple of the difference
of the two grouplikes: any such element would commute with `g`. -/
theorem nontrivial_skewPrimitive (a : k) : T.x ≠ a • (1 - T.g) := by
  intro h
  apply T.not_commute
  rw [h]
  exact ((Commute.one_right _).sub_right (Commute.refl _)).smul_right _

section Hopf
open Coalgebra Bialgebra HopfAlgebra

variable {H : Type*} [Ring H] [HopfAlgebra k H]
    (U : TaftGenerators (counitAlgHom k H) n q)

/-- The Taft coproduct gives S²(x) = gxg⁻¹ = qx. -/
theorem antipode_sq_x (hg : IsGroupLikeElem k U.g) (hx : IsSkewPrimitiveElem k 1 U.g U.x) :
    antipode k (antipode k U.x) = q • U.x := by
  have sx := hx.antipode_eq hg
  rw [antipode_one, one_mul] at sx
  rw [sx, map_neg, antipode_mul_antidistrib, hg.antipode_antipode, sx,
    mul_neg, neg_neg, ← mul_assoc, U.comm, smul_mul_assoc, mul_assoc,
    hg.mul_antipode_cancel, mul_one]

theorem antipode_sq_ne_one (hg : IsGroupLikeElem k U.g) (hx : IsSkewPrimitiveElem k 1 U.g U.x) :
    antipode k (A := H) ^ 2 ≠ 1 := by
  intro h
  have eq : antipode k (antipode k U.x) = U.x := congrArg (fun f : Module.End k H => f U.x) h
  apply U.primitive.ne_one U.two_le
  apply smul_left_injective k U.x_ne_zero
  exact (U.antipode_sq_x hg hx).symm.trans (eq.trans (one_smul k _).symm)

theorem not_cocomm (hg : IsGroupLikeElem k U.g) (hx : IsSkewPrimitiveElem k 1 U.g U.x) :
    ¬ IsCocomm k H := fun _ => U.antipode_sq_ne_one hg hx (antipode_sq_of_cocomm k H)

end Hopf
end TaftGenerators
end CatLib
