/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:03:00 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightSpace
public import CatLib.RepresentationTheory.Projective.WeightRadical
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The determinant obstruction in the weight algebra

Matrices of coset representatives form a basis of the span of K.
Left multiplication therefore shows that a scalar commutator of two
units in this span has order dividing [K : A]. On an elementary
abelian 2-section this rules out every nontrivial scalar of odd order.
-/

public section
namespace CatLib.ProjectiveRep.WeightModel

open Subgroup Module

variable {E k : Type*} [Group E] [Finite E] [Field k]
    {G A K : Subgroup E} {χ : E → kˣ} {D : Type*} [Ring D] [Algebra k D]
    (M : WeightModel G A χ D)

/-- The translates of the coefficient at the identity coset are dual
to the matrices of any transversal. -/
theorem finrank_space (kg : K ≤ G) :
    Module.finrank k (M.space K) = A.relIndex K := by
  classical
  let Q := K ⧸ A.subgroupOf K
  let := Fintype.ofFinite Q
  let t : Q → K := Quotient.out
  have rep (q : Q) : (t q : Q) = q := Quotient.out_eq' q
  let f (q : Q) := M.ρ (t q).val
  have inG (q : Q) : (t q).val ∈ G := kg (t q).property
  have span : M.space K = Submodule.span k (Set.range f) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨g, hg, rfl⟩
      let q : Q := (⟨g, hg⟩ : K)
      have a0 := QuotientGroup.eq.mp (show (t q : Q) = ((⟨g, hg⟩ : K) : Q) from rep q)
      have a : (t q).val⁻¹ * g ∈ A := a0
      have eq : M.ρ g = (χ ((t q).val⁻¹ * g) : k) • f q := by
        have prod := M.mul (inG q) (G.mul_mem (G.inv_mem (inG q)) (kg hg))
        rw [mul_inv_cancel_left, M.scalar a, mul_smul_comm, mul_one] at prod
        exact prod
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q))
    · rintro _ ⟨q, rfl⟩
      exact M.mem (t q).property
  have independent : LinearIndependent k f := by
    refine Fintype.linearIndependent_iff.mpr fun c zero q => ?_
    have e := congrArg (fun z : D => M.τ (M.ρ (t q).val⁻¹ * z)) zero
    rw [mul_zero, map_zero, Finset.mul_sum, map_sum, Finset.sum_eq_single q] at e
    · simpa only [f, mul_smul_comm, M.inv_mul (inG q), map_smul, M.unit, smul_eq_mul,
        mul_one] using e
    · intro s _ ne
      have outside : (t q).val⁻¹ * (t s).val ∉ A := by
        intro a
        have same : (t q : Q) = (t s : Q) := QuotientGroup.eq.mpr a
        exact ne ((rep s).symm.trans (same.symm.trans (rep q)))
      have mem := G.mul_mem (G.inv_mem (inG q)) (inG s)
      dsimp only [f]
      rw [mul_smul_comm, ← M.mul (G.inv_mem (inG q)) (inG s), map_smul,
        M.vanish mem outside, smul_zero]
    · simp
  rw [span, finrank_span_eq_card independent, ← Nat.card_eq_fintype_card]
  rfl

/-- Restrict left multiplication by a unit to the span of K.
Invertibility in the ambient ring suffices for injectivity. -/
private noncomputable def leftMul (kg : K ≤ G) (u : Dˣ) (hu : (u : D) ∈ M.space K) :
    Module.End k (M.space K) where
  toFun z := ⟨(u : D) * z.val, M.mul_mem kg hu z.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

omit [Finite E] in
private theorem leftMul_det_ne (kg : K ≤ G) (u : Dˣ) (hu : (u : D) ∈ M.space K) :
    (M.leftMul kg u hu).det ≠ 0 := by
  intro h
  apply (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
  apply LinearMap.ker_eq_bot.mpr
  intro a b e
  apply Subtype.ext
  have eq : (u : D) * a.val = (u : D) * b.val := congrArg Subtype.val e
  exact u.isUnit.mul_left_cancel eq

/-- The scalar commutator is killed by the relative index. -/
theorem scalar_pow_relIndex (kg : K ≤ G) (u v : Dˣ)
    (hu : (u : D) ∈ M.space K) (hv : (v : D) ∈ M.space K)
    {c : k} (eq : (u : D) * (v : D) = c • ((v : D) * (u : D))) :
    c ^ A.relIndex K = 1 := by
  have relation : M.leftMul kg u hu * M.leftMul kg v hv =
      c • (M.leftMul kg v hv * M.leftMul kg u hu) := by
    refine LinearMap.ext fun z => Subtype.ext ?_
    change (u : D) * ((v : D) * z.val) = c • ((v : D) * ((u : D) * z.val))
    rw [← mul_assoc, eq, smul_mul_assoc, mul_assoc]
  have e := congrArg LinearMap.det relation
  rw [LinearMap.det_smul, map_mul, map_mul, M.finrank_space kg, mul_comm] at e
  exact mul_right_cancel₀ (mul_ne_zero (M.leftMul_det_ne kg v hv) (M.leftMul_det_ne kg u hu))
    (e.symm.trans (one_mul _).symm)

/-- A scalar commutator of odd order on a section of exponent two
is trivial. No nondegeneracy of the pairing is required. -/
theorem scalar_of_odd (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G)
    (exp : ∀ b ∈ K, b ^ 2 ∈ A) (u v : Dˣ)
    (hu : (u : D) ∈ M.space K) (hv : (v : D) ∈ M.space K)
    {c : k} (eq : (u : D) * (v : D) = c • ((v : D) * (u : D)))
    {m : ℕ} (odd : Odd m) (pow : c ^ m = 1) : c = 1 := by
  obtain ⟨n, idx⟩ := w.relIndex_pow_of_exponent ak kg Nat.prime_two exp
  have killed := M.scalar_pow_relIndex kg u v hu hv eq
  rw [idx] at killed
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes ((Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨r, hr⟩ := odd; omega : ¬ 2 ∣ m)).pow_left n) (orderOf_dvd_of_pow_eq_one killed)
    (orderOf_dvd_of_pow_eq_one pow)

end CatLib.ProjectiveRep.WeightModel
