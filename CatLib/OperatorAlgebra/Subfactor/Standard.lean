/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:14:03 +08:00
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Tracial standard forms of finite factors -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open ContinuousLinearMap

/-- A finite factor in its tracial standard form on L². The two mutual
commutants describe the von Neumann closure in these coordinates.
No dimension, module decomposition or trace uniqueness is stipulated. -/
structure Standard (A : Type) [CStarAlgebra A] where
  H : Type
  [normed : NormedAddCommGroup H]
  [space : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  tr : A →ₗ[ℂ] ℂ
  normalized : tr 1 = 1
  cyclic (x y : A) : tr (x*y) = tr (y*x)
  v : A →ₗ[ℂ] H
  dense : DenseRange v
  faithful : Function.Injective v
  inner (x y : A) : ⟪v x, v y⟫_ℂ = tr (y * star x)
  L : A →ₗ[ℂ] (H →L[ℂ] H)
  R : A →ₗ[ℂ] (H →L[ℂ] H)
  left (x y : A) : L x (v y) = v (x*y)
  right (x y : A) : R x (v y) = v (y*x)
  commL (T : H →L[ℂ] H) : (∀ a ξ, T (L a ξ) = L a (T ξ)) → ∃ b, T = R b
  commR (T : H →L[ℂ] H) : (∀ a ξ, T (R a ξ) = R a (T ξ)) → ∃ b, T = L b
  center (z : A) : (∀ a, a * z = z * a) → ∃ c : ℂ, z = c • (1 : A)

attribute [instance] Standard.normed Standard.space Standard.complete

namespace Standard
variable {A : Type} [CStarAlgebra A] (F : Standard A)

theorem ext {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : F.H → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a, f (F.v a) = g (F.v a)) : f = g :=
  F.dense.equalizer hf hg (funext h)

theorem adjoint_trace (a : A) : F.tr (star a) = star (F.tr a) := by
  have h := inner_conj_symm (𝕜:=ℂ) (F.v a) (F.v 1)
  simpa [F.inner,Complex.star_def,eq_comm] using h

theorem norm_sq (a : A) : ‖F.v a‖ ^ 2 = (F.tr (a * star a)).re := by
  rw [← F.inner,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem adjL (a : A) : adjoint (F.L a) = F.L (star a) := by
  apply ContinuousLinearMap.ext
  apply congrFun
  apply F.ext (by fun_prop) (by fun_prop)
  intro x
  apply ext_inner_right ℂ
  apply congrFun
  apply F.ext (by fun_prop) (by fun_prop)
  intro y
  rw [adjoint_inner_left,F.left,F.left,F.inner,F.inner,star_mul,star_star,← mul_assoc]
  rw [mul_assoc,F.cyclic]

theorem adjR (a : A) : adjoint (F.R a) = F.R (star a) := by
  apply ContinuousLinearMap.ext
  apply congrFun
  apply F.ext (by fun_prop) (by fun_prop)
  intro x
  apply ext_inner_right ℂ
  apply congrFun
  apply F.ext (by fun_prop) (by fun_prop)
  intro y
  rw [adjoint_inner_left,F.right,F.right,F.inner,F.inner,star_mul,star_star,mul_assoc]

theorem commute (x y : A) (ξ : F.H) : F.L x (F.R y ξ) = F.R y (F.L x ξ) := by
  suffices h : (fun z => F.L x (F.R y z)) = fun z => F.R y (F.L x z) from congrFun h ξ
  exact F.ext (by fun_prop) (by fun_prop) fun z => by simp [F.left,F.right,mul_assoc]

theorem rmul (x y : A) (ξ : F.H) : F.R (x*y) ξ = F.R y (F.R x ξ) := by
  suffices h : ⇑(F.R (x*y)) = fun z => F.R y (F.R x z) from congrFun h ξ
  exact F.ext (by fun_prop) (by fun_prop) fun z => by simp [F.right,mul_assoc]

theorem rone (ξ : F.H) : F.R 1 ξ = ξ := by
  suffices h : ⇑(F.R 1) = id from congrFun h ξ
  exact F.ext (by fun_prop) (by fun_prop) fun z => by simp [F.right]

/-- Every right-bounded vector in the standard representation is
represented by an element of the algebra. -/
theorem bounded (ξ : F.H) (h : ∃ C : ℝ, ∀ a : A, ‖F.R a ξ‖ ≤ C * ‖F.v a‖) :
    ∃ b : A, F.v b = ξ := by
  let f : A →ₗ[ℂ] F.H := {
    toFun := fun a => F.R a ξ
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  let T := f.extendOfNorm F.v
  have e (a : A) : T (F.v a) = F.R a ξ := LinearMap.extendOfNorm_eq F.dense h a
  have c (a : A) : (fun z => T (F.R a z)) = fun z => F.R a (T z) :=
    F.ext (by fun_prop) (by fun_prop) fun z => by rw [F.right,e,e,F.rmul]
  obtain ⟨b,t⟩ := F.commR T fun a => congrFun (c a)
  exact ⟨b,by simpa [t,F.left,F.rone] using e 1⟩

end Standard

end CatLib.Subfactor
