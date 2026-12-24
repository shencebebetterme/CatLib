/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:25:35 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveTraceDecomposition
public import Mathlib.Analysis.Matrix.Order

/-! # Positive functionals on a finite-dimensional tracial star algebra

A functional which is nonnegative on squares is represented by a positive
density for the trace. The proof tests each simple block on rank-one
operators. A separating vector then realises every positive functional
in its cyclic subspace.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

theorem ext_right (ht : IsPositiveTrace t) {x y : A} (h : ∀ z, t (x * z) = t (y * z)) : x = y := by
  by_contra ne
  obtain ⟨r,hr,e⟩ := ht.2.2 _ (sub_ne_zero.mpr ne)
  rw [sub_mul,map_sub,h,sub_self] at e
  exact hr.ne' (Complex.ofReal_injective (by simpa using e.symm))

theorem square_nonneg (ht : IsPositiveTrace t) (a : A) : 0 ≤ t (star a * a) := by
  rw [ht.1]
  by_cases h : a = 0
  · simp [h]
  obtain ⟨r,hr,h⟩ := ht.2.2 a h
  rw [h]
  exact Complex.zero_le_real.mpr hr.le

variable [FiniteDimensional ℂ A]

include ht in
theorem density (f : A →ₗ[ℂ] ℂ) : ∃ a : A, ∀ x, f x = t (a * x) := by
  let E : A →ₗ[ℂ] A →ₗ[ℂ] ℂ := (LinearMap.mul ℂ A).compr₂ t
  have inj : Function.Injective E := fun _ _ h => ht.ext_right (DFunLike.congr_fun h)
  have dim : Module.finrank ℂ A = Module.finrank ℂ (A →ₗ[ℂ] ℂ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  obtain ⟨a,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj f
  exact ⟨a, fun _ => rfl⟩

include ht in
theorem square_of_tests (a : A) (ha : star a = a) (h : ∀ x, 0 ≤ t (a * (x * star x))) :
    ∃ z : A, a = star z * z := by
  classical
  obtain ⟨n,d,hd,e,w,hw,ht'⟩ := ht.exists_starAlgEquiv_matrix_blocks
  let := hd
  have pos (i : Fin n) : 0 ≤ e a i := by
    rw [Matrix.nonneg_iff_posSemidef,Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_,fun v => ?_⟩
    · exact congrFun ((map_star e a).symm.trans (congrArg e ha)) i
    let u : Fin (d i) → ℂ := Pi.single 0 1
    let B := vecMulVec v u
    let y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ := Pi.single i B
    have r := h (e.symm y)
    rw [ht',map_mul,map_mul,map_star,e.apply_symm_apply,Finset.sum_eq_single i] at r
    · have b : B * star B = vecMulVec v (star v) := by
        have eu : u ⬝ᵥ star u = 1 := by simp [u]
        rw [star_eq_conjTranspose,conjTranspose_vecMulVec,vecMulVec_mul_vecMulVec,eu,one_smul]
      simp only [Pi.mul_apply,Pi.star_apply,y,Pi.single_eq_same,b,
        mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ (star v)] at r
      have k := _root_.mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (hw i).le)) r
      rwa [Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')] at k
    · intro j _ hj
      simp [y,Pi.single_eq_of_ne hj]
    · simp
  choose z hz using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (pos i)
  refine ⟨e.symm z,e.injective ?_⟩
  change e a = e (star (e.symm z) * e.symm z)
  rw [map_mul,map_star,e.apply_symm_apply]
  exact funext hz

include ht in
theorem positive_density (f : A →ₗ[ℂ] ℂ) (hs : ∀ x, f (star x) = star (f x))
    (h : ∀ x, 0 ≤ f (star x * x)) :
    ∃ z : A, ∀ x, f x = t (star z * z * x) := by
  obtain ⟨a,hf⟩ := ht.density f
  have sa : star a = a := by
    apply ht.ext_right
    intro x
    rw [ht.1,← star_star x,← star_mul,ht.2.1,← hf,hs,star_star,hf,star_star]
  obtain ⟨z,rfl⟩ := ht.square_of_tests a sa fun x => by
    rw [← hf]
    simpa only [star_star] using h (star x)
  exact ⟨z,hf⟩

include ht in
/-- Every positive density occurs as a translate of a single faithful
positive functional. The translating element need not be invertible. -/
theorem translate_density (f : A →ₗ[ℂ] ℂ) (hs : ∀ x, f (star x) = star (f x))
    (h : ∀ x, 0 ≤ f (star x * x)) (sep : ∀ x, f (star x * x) = 0 → x = 0)
    (z : A) : ∃ a : A, ∀ x, f (star a * x * a) = t (star z * z * x) := by
  obtain ⟨b,hb⟩ := ht.positive_density f hs h
  have inj : Function.Injective (LinearMap.mulRight ℂ (star b)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x * star b = 0 at hx
    apply sep
    rw [hb,← mul_assoc,ht.1,← mul_assoc x,← mul_assoc x,hx,zero_mul,zero_mul,map_zero]
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective.mp inj) (star z)
  change a * star b = star z at ha
  have k := congrArg star ha
  rw [star_mul,star_star,star_star] at k
  refine ⟨a,fun x => ?_⟩
  rw [hb,← mul_assoc,ht.1,← mul_assoc a,← mul_assoc a,ha,mul_assoc (star z) b,
    ← mul_assoc b,k,← mul_assoc]

end CatLib.IsPositiveTrace
