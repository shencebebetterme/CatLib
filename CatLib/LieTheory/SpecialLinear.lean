/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:51:34 +08:00
-/
module

public import CatLib.LieTheory.Semisimple
public import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Irreducible

/-! # Defining representations of the special linear group and Lie algebra -/

@[expose] public section

namespace CatLib.LieTheory
open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
/-- If a nonzero subspace is closed under all off-diagonal matrix units `Eᵢⱼ`,
then it contains every coordinate vector and hence equals the whole space. -/
theorem eq_top_of_matrixUnits_mem (U : Submodule K (n → K)) (hne : U ≠ ⊥)
    (h : ∀ (i j : n), i ≠ j → ∀ v ∈ U, (Matrix.single i j (1 : K)) *ᵥ v ∈ U) : U = ⊤ := by
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv0
  have transport (i j : n) (hij : i ≠ j) (w : n → K) (hw : w ∈ U) (hw' : w j ≠ 0) :
      Pi.single i 1 ∈ U := by
    have he := U.smul_mem (w j)⁻¹ (h i j hij w hw)
    simpa [Matrix.single_mulVec_eq, smul_smul, hw'] using he
  have allmem (i : n) : Pi.single i (1 : K) ∈ U := by
    rcases ne_or_eq i j with hij | rfl
    · exact transport i j hij v hv hj
    · rcases subsingleton_or_nontrivial n with hs | hn
      · have he : (v i)⁻¹ • v = Pi.single i (1 : K) := by
          ext k
          rw [Subsingleton.elim k i]
          simp [hj]
        exact he ▸ U.smul_mem _ hv
      · obtain ⟨k,hk⟩ := exists_ne i
        exact transport i k hk.symm _ (transport k i hk v hv hj) (by simp)
  apply top_unique
  intro w _
  rw [← (Pi.basisFun K n).sum_repr w]
  exact U.sum_mem fun i _ ↦ U.smul_mem _ (by simpa using allmem i)

/-- The defining Lie module for `sl(n,K)` is irreducible over every field.
Its off-diagonal generators include each `Eᵢⱼ`. -/
theorem specialLinear_standard_irreducible [Nonempty n] :
    LieModule.IsIrreducible K (SpecialLinear.sl n K) (n → K) := by
  apply LieModule.IsIrreducible.mk
  intro U hu
  apply (LieSubmodule.toSubmodule_eq_top U).mp
  apply eq_top_of_matrixUnits_mem U.toSubmodule (fun h ↦ hu ((LieSubmodule.toSubmodule_eq_bot U).mp h))
  intro i j hij v hv
  exact U.lie_mem (x := SpecialLinear.single i j hij (1 : K)) hv

/-- The action of `SL(n,K)` on `Kⁿ` is irreducible over every field (Kirillov,
Example 4.17). Subtracting the identity from a transvection recovers a matrix unit. -/
theorem specialLinearGroup_standard_irreducible [Nonempty n] :
    Representation.IsIrreducible
      (Representation.ofDistribMulAction K (Matrix.SpecialLinearGroup n K) (n → K)) := by
  let ρ := Representation.ofDistribMulAction K (SpecialLinearGroup n K) (n → K)
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun he ↦
    bot_ne_top (α := Submodule K (n → K)) (congrArg Subrepresentation.toSubmodule he)⟩⟩
  change IsSimpleOrder (Subrepresentation ρ)
  apply IsSimpleOrder.of_forall_eq_top
  intro U hu
  suffices h : U.toSubmodule = ⊤ by
    ext v
    change v ∈ U.toSubmodule ↔ v ∈ (⊤ : Submodule K (n → K))
    rw [h]
  apply eq_top_of_matrixUnits_mem U.toSubmodule
  · intro h
    apply hu
    ext v
    change v ∈ U.toSubmodule ↔ v ∈ (⊥ : Submodule K (n → K))
    rw [h]
  intro i j hij v hv
  have hm := U.apply_mem_toSubmodule (Matrix.SpecialLinearGroup.transvection hij (1 : K)) hv
  change (Matrix.transvection i j (1 : K)) *ᵥ v ∈ U.toSubmodule at hm
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec] at hm
  exact (U.toSubmodule.add_mem_iff_right hv).mp hm

/-- The radical of `sl(n,K)` vanishes over an algebraically closed field of
characteristic zero. The defining representation is faithful, irreducible and trace-free. -/
theorem specialLinear_hasTrivialRadical [CharZero K] [IsAlgClosed K] [Nonempty n] :
    HasTrivialRadical K (SpecialLinear.sl n K) := by
  have := specialLinear_standard_irreducible (K := K) (n := n)
  apply LieAlgebra.hasTrivialRadical_of_isIrreducible_of_isFaithful K _ (n → K)
  intro x
  change LinearMap.trace K _ (x.val.toLin') = 0
  rw [Matrix.trace_toLin'_eq]
  exact x.property
/-- Over an algebraically closed field of characteristic zero, `sl(n,K)`
is semisimple (Kirillov, Theorem 5.49). -/
theorem specialLinear_semisimple [CharZero K] [IsAlgClosed K] [Nonempty n] :
    IsSemisimple K (SpecialLinear.sl n K) := by
  have := specialLinear_hasTrivialRadical (K := K) (n := n)
  infer_instance
/-- For perfect `slₙ`, a square matrix belongs to `[glₙ,glₙ]` exactly when its
trace vanishes. The trace kills commutators and inclusion preserves derived series. -/
theorem mem_matrix_derived_iff_trace_zero_of_perfect
    (h : derivedSeries K (SpecialLinear.sl n K) 1 = ⊤) (A : Matrix n n K) :
    A ∈ derivedSeries K (Matrix n n K) 1 ↔ A.trace = 0 := by
  constructor
  · intro hA
    change A ∈ (LieIdeal.toLieSubalgebra K _ (derivedSeries K (Matrix n n K) 1)).toSubmodule at hA
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hA
    change A ∈ (Matrix.traceLinearMap n K K).ker
    apply (Submodule.span_le.mpr ?_) hA
    rintro _ ⟨x,y,rfl⟩
    exact LieAlgebra.matrix_trace_commutator_zero n K x y
  · intro hA
    let f := (SpecialLinear.sl n K).incl
    have hm := LieIdeal.derivedSeries_map_le (f := f) 1
    exact hm (LieIdeal.mem_map (f := f) (x := (⟨A,hA⟩ : SpecialLinear.sl n K))
      (h ▸ LieSubmodule.mem_top _))
/-- In characteristic zero over an algebraically closed field, `[glₙ,glₙ]` is
exactly the space of trace-zero matrices (Kirillov, Example 5.21). -/
theorem mem_matrix_derived_iff_trace_zero [CharZero K] [IsAlgClosed K] [Nonempty n]
    (A : Matrix n n K) : A ∈ derivedSeries K (Matrix n n K) 1 ↔ A.trace = 0 := by
  have := specialLinear_semisimple (K := K) (n := n)
  exact mem_matrix_derived_iff_trace_zero_of_perfect
    (semisimple_commutator_eq_top K (SpecialLinear.sl n K)) A

end CatLib.LieTheory
