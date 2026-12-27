/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:42:50 +08:00
-/
module

public import CatLib.FusionRing.Dimension.PositiveModulePerron

/-! # Action graphs of generators of a based ring

A partition respected by the generators is respected by the entire based
ring. Positivity is needed when passing from a product to its constituents.
-/

@[expose] public section
namespace CatLib
open Finset
open scoped Classical
set_option maxHeartbeats 450000

variable {I A J : Type*} [Ring A] [Fintype I] [Fintype J]

theorem BasedRingData.generated_respects_partition (B : BasedRingData I A)
    (F : A →+* Matrix J J ℤ) (nn : ∀ i x y, 0 ≤ F (B.basis i) y x)
    (du : ∀ i, F (B.basis (B.dual i)) = (F (B.basis i)).transpose)
    {S : Set I} (P : J → Prop)
    (hp : ∀ i ∈ S, ∀ x y, F (B.basis i) y x ≠ 0 → (P x ↔ P y))
    {i : I} (gen : B.Generated S i) :
    ∀ x y, F (B.basis i) y x ≠ 0 → (P x ↔ P y) := by
  have extract (a : A) (pos : ∀ i, 0 ≤ B.basis.repr a i)
      (pres : ∀ x y, F a y x ≠ 0 → (P x ↔ P y))
      {i : I} (ne : B.basis.repr a i ≠ 0) (x y : J) (nz : F (B.basis i) y x ≠ 0) :
      P x ↔ P y := by
    apply pres x y
    apply ne_of_gt
    conv => rhs; rw [← B.basis.sum_repr a, map_sum, Matrix.sum_apply]
    simp only [map_zsmul, Matrix.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
    exact sum_pos' (fun l _ => mul_nonneg (pos l) (nn l x y))
      ⟨i,mem_univ _,mul_pos (lt_of_le_of_ne (pos i) ne.symm) (lt_of_le_of_ne (nn i x y) nz.symm)⟩
  induction gen with
  | of_mem hi => exact hp _ hi
  | unit h =>
    refine extract 1 B.one_nonneg ?_ h
    intro x y nz
    by_cases e : y = x
    · rw [e]
    exact (nz (by rw [map_one,Matrix.one_apply_ne e])).elim
  | dual _ ih =>
    intro x y h
    rw [du,Matrix.transpose_apply] at h
    exact (ih y x h).symm
  | @mul i j k hi hj ne a b =>
    refine extract _ (B.mul_nonneg i j) ?_ ne
    intro x y h
    rw [map_mul,Matrix.mul_apply] at h
    obtain ⟨l,_,nz⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp nz
    exact (b x l v).trans (a l y u)

end CatLib
