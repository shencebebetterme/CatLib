/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:55:18 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveMatrix
public import Mathlib.Analysis.Complex.Order

/-! # A positive eigenline in complex function coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.PositiveMatrix
open scoped ComplexOrder Classical
open Matrix
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I] [Nonempty I]

/-- A complex linear map strictly improving positivity on coordinate
vectors has a positive eigenline, unique in its eigenspace. -/
theorem positive_eigenline (T : (I → ℂ) →ₗ[ℂ] (I → ℂ))
    (pos : ∀ j i, 0 < T (Pi.single j 1) i) :
    ∃ (r : ℝ) (x : I → ℂ), 0 < r ∧ (∀ i, 0 < x i) ∧ T x = (r : ℂ) • x ∧
      ∀ y, 0 ≤ y → y ≠ 0 → T y = (r : ℂ) • y → ∃ c : ℝ, 0 < c ∧ y = (c : ℂ) • x := by
  let M : Matrix I I ℝ := fun i j => (T (Pi.single j 1) i).re
  have m (i j) : 0 < M i j := (Complex.pos_iff.mp (pos j i)).1
  let lift (x : I → ℝ) (i : I) : ℂ := x i
  have inj : Function.Injective lift := fun _ _ h => funext fun i =>
    Complex.ofReal_injective (congrFun h i)
  have scale (r : ℝ) (x : I → ℝ) : lift (r • x) = (r : ℂ) • lift x := by
    ext1 i
    exact Complex.ofReal_mul r (x i)
  have eq (x : I → ℝ) : T (lift x) = lift (M *ᵥ x) := by
    have w : lift x = ∑ j, (x j : ℂ) • (Pi.single j 1 : I → ℂ) := by
      ext1 i
      simp [Finset.sum_apply,Pi.single_apply,lift]
    rw [w,map_sum]
    ext1 i
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,lift,mulVec,dotProduct,
      Complex.ofReal_sum,Complex.ofReal_mul,M]
    refine Finset.sum_congr rfl fun j _ => ?_
    have z : ((T (Pi.single j 1) i).re : ℂ) = T (Pi.single j 1) i :=
      Complex.ext rfl (Complex.pos_iff.mp (pos j i)).2
    rw [z,mul_comm]
  obtain ⟨r,d,hr,hd,ed⟩ := exists_positive_eigenvector M m
  refine ⟨r,lift d,hr,fun i => Complex.pos_iff.mpr ⟨hd i,rfl⟩,by rw [eq,ed,scale],?_⟩
  intro y hy ny ey
  let v := fun i => (y i).re
  have yv : lift v = y := funext fun i => Complex.ext rfl (Complex.nonneg_iff.mp (hy i)).2
  have ev : M *ᵥ v = r • v := inj (by rw [← eq,scale,yv,ey])
  obtain ⟨c,hc⟩ := eigenvector_proportional M m hd ed ev
  have e : y = (c : ℂ) • lift d := by rw [← yv,← scale,show v = c • d from funext hc]
  have hn : c ≠ 0 := fun h => ny (by rw [e,h,Complex.ofReal_zero,zero_smul])
  let i := Classical.arbitrary I
  have hp := (Complex.nonneg_iff.mp (hy i)).1
  exact ⟨c,lt_of_le_of_ne (nonneg_of_mul_nonneg_left ((hc i) ▸ (show 0 ≤ v i from hp)) (hd i)) hn.symm,e⟩

end CatLib.PositiveMatrix
