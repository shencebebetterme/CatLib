/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:52:13 +08:00
-/
module

public import CatLib.LieTheory.TraceCriterion
public import CatLib.LieTheory.SolvableSeries
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! # The real rotation algebra and the translation radical -/

@[expose] public section
namespace CatLib.LieTheory
open Matrix LieAlgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The defining representation of the real orthogonal Lie algebra has a
nondegenerate trace form. On skew matrices its negative is the Frobenius norm squared. -/
theorem realOrthogonal_traceForm_nondegenerate (n : ℕ) :
    (traceForm ℝ (Orthogonal.so (Fin n) ℝ) (Fin n → ℝ)).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  apply eq_bot_iff.mpr
  intro A hA
  change A = 0
  have hv : traceForm ℝ (Orthogonal.so (Fin n) ℝ) (Fin n → ℝ) A A = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hA) A
  change LinearMap.trace ℝ _ (A.val.toLin'.comp A.val.toLin') = 0 at hv
  rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at hv
  apply Subtype.ext
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hT : A.val.conjTranspose = -A.val := by
    simpa using (Orthogonal.mem_so (Fin n) ℝ A.val).mp A.property
  rw [hT, neg_mul, Matrix.trace_neg, hv, neg_zero]

/-- In dimension greater than two, the center of the real skew matrices is zero.
Commuting with the elementary rotations isolates every off-diagonal entry. -/
theorem realOrthogonal_center_eq_bot {n : ℕ} (hn : 2 < n) :
    LieAlgebra.center ℝ (Orthogonal.so (Fin n) ℝ) = ⊥ := by
  apply eq_bot_iff.mpr
  intro A hA
  change A = 0
  have ht := (Orthogonal.mem_so (Fin n) ℝ A.val).mp A.property
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst j
    have h := congrFun (congrFun ht i) i
    change A.val i i = - A.val i i at h
    change A.val i i = 0
    linarith
  · obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    let B : Orthogonal.so (Fin n) ℝ := ⟨Matrix.single j k (1 : ℝ) - Matrix.single k j (1 : ℝ),
      (Orthogonal.mem_so (Fin n) ℝ _).mpr (by simp [Matrix.transpose_sub, Matrix.transpose_single, neg_sub])⟩
    have hb := (show ∀ X, ⁅X, A⁆ = 0 from hA) B
    have m := congrArg (fun X : Orthogonal.so (Fin n) ℝ => X.val i k) hb
    change ((Matrix.single j k (1 : ℝ) - Matrix.single k j (1 : ℝ)) * A.val -
      A.val * (Matrix.single j k (1 : ℝ) - Matrix.single k j (1 : ℝ))) i k = 0 at m
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_apply_of_ne, hij, hki.symm,
      Matrix.mul_single_apply_same, Matrix.mul_single_apply_of_ne, hkj] at m
    exact m

/-- The ordinary real rotation Lie algebra so(n) is semisimple for n ≥ 3. -/
theorem realOrthogonal_isSemisimple {n : ℕ} (hn : 2 < n) :
    IsSemisimple ℝ (Orthogonal.so (Fin n) ℝ) := by
  have := hasCentralRadical_of_nondegenerate_traceForm ℝ (Orthogonal.so (Fin n) ℝ) (Fin n → ℝ)
    (realOrthogonal_traceForm_nondegenerate n)
  have : HasTrivialRadical ℝ (Orthogonal.so (Fin n) ℝ) :=
    ⟨by rw [radical_eq_center, realOrthogonal_center_eq_bot hn]⟩
  infer_instance

/-- In a semidirect sum of an abelian translation algebra with a real rotation
algebra of dimension parameter n ≥ 3, the radical is precisely the translations,
the kernel of the projection to the rotations. This includes the Euclidean motion algebra. -/
theorem radical_rotation_semidirect {n : ℕ} (hn : 2 < n)
    (V : Type*) [LieRing V] [LieAlgebra ℝ V] [IsLieAbelian V]
    (ψ : Orthogonal.so (Fin n) ℝ →ₗ⁅ℝ⁆ LieDerivation ℝ V V)
    [FiniteDimensional ℝ V] :
    radical ℝ (LieAlgebra.SemiDirectSum V (Orthogonal.so (Fin n) ℝ) ψ) = (SemiDirectSum.projr ψ).ker := by
  have : FiniteDimensional ℝ (LieAlgebra.SemiDirectSum V (Orthogonal.so (Fin n) ℝ) ψ) :=
    Module.Finite.equiv (SemiDirectSum.toProdl ψ).symm
  let p := SemiDirectSum.projr ψ
  have ab : IsLieAbelian p.ker := by
    constructor
    intro x y
    have hx : x.val.right = 0 := x.property
    have hy : y.val.right = 0 := y.property
    apply Subtype.ext
    apply SemiDirectSum.ext <;> simp [SemiDirectSum.lie_eq_mk, hx, hy, trivial_lie_zero]
  have := realOrthogonal_isSemisimple hn
  have h := comap_radical_of_surjective p (SemiDirectSum.projr_surjective ψ)
  rw [← h, radical_eq_bot]
  rfl

end CatLib.LieTheory
