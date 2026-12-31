/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:12:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParameterDigits
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Preserving independence of p-digits by separable extension -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

variable {p : ℕ} [Fact p.Prime]

theorem extend_independent {I F L : Type} [Fintype I] [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] [CharP F p]
    (u : I → F) (free : ∀ a : I → F, ∑ i, u i * (a i)^p = 0 → ∀ i, a i = 0)
    (a : I → L) (zero : ∑ i, algebraMap F L (u i) * (a i)^p = 0) : ∀ i, a i = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  let B := Module.finBasis F L
  have lin : LinearIndependent F (fun j => B j ^ p) := by
    simpa only [pow_one] using B.linearIndependent.map_pow_expChar_pow_of_isSeparable p 1
  let c (j : Fin (Module.finrank F L)) := ∑ i, u i * (B.repr (a i) j)^p
  have z : ∑ j, c j • (B j)^p = 0 := by
    simp_rw [c,Finset.sum_smul]
    rw [Finset.sum_comm,← zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← B.sum_repr (a i),sum_pow_char p,Finset.mul_sum]
    simp only [Algebra.smul_def,map_mul,map_pow,mul_pow,mul_assoc]
  have d := Fintype.linearIndependent_iff.mp lin c z
  intro i
  apply B.repr.injective
  ext j
  rw [map_zero]
  exact free (fun l => B.repr (a l) j) (d j) i

open IntermediateField

variable {J k K : Type} [Fintype J] [Field k] [Field K] [Algebra k K]
    [CharP k p] {z : J → K} {F L : IntermediateField k K}

omit [Fact p.Prime] [CharP k p] in
theorem digit_mem (m : ∀ j, z j ∈ F) (i : J → Fin p) : digit z i ∈ F := by
  unfold digit mon
  exact prod_mem fun j _ => pow_mem (m j) _

theorem separable_independent [Algebra F L] [IsScalarTower F L K] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (m : ∀ j, z j ∈ F) (ind : Independent p z F.toSubring) :
    Independent p z L.toSubring := by
  let _ : CharP F p := F.charP p
  intro a ha zero
  let u (i : J → Fin p) : F := ⟨_,digit_mem m i⟩
  let b (i : J → Fin p) : L := ⟨_,ha i⟩
  have free (c : (J → Fin p) → F) (h : ∑ i, u i * (c i)^p = 0) : ∀ i, c i = 0 := by
    have h' := congrArg (algebraMap F K) h
    simp only [map_sum,map_mul,map_pow,map_zero] at h'
    exact fun i => Subtype.ext (ind (fun j => (c j).val) (fun j => (c j).2) h' i)
  have eq : ∑ i, algebraMap F L (u i) * (b i)^p = 0 := by
    apply (algebraMap L K).injective
    simp only [map_sum,map_mul,map_pow,map_zero,← IsScalarTower.algebraMap_apply F L K]
    exact zero
  exact fun i => congrArg Subtype.val (extend_independent u free b eq i)

theorem parameter_independent (ind : AlgebraicIndependent k z)
    [Algebra (adjoin k (range z)) L] [IsScalarTower (adjoin k (range z)) L K]
    [FiniteDimensional (adjoin k (range z)) L] [Algebra.IsSeparable (adjoin k (range z)) L]
    {D : Subring K} : Independent p z (normRing D L) :=
  fun a ha => separable_independent (L := L) (fun j => subset_adjoin _ _ (mem_range_self j))
    (rational_independent ind) a (fun i => (ha i).1)

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
