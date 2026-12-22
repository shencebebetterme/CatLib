/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:16:53 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Average

/-! # Vector traces on uniformly bounded sets -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Standard
variable {A : Type} [CStarAlgebra A] (F : Standard A)

open Set
variable {I : Type} [Fintype I] (w : I → F.H)

def vectorTrace : A →ₗ[ℂ] ℂ where
  toFun a := ∑ i, ⟪w i,F.R a (w i)⟫_ℂ
  map_add' x y := by simp [inner_add_right,Finset.sum_add_distrib]
  map_smul' c x := by simp [inner_smul_right,Finset.mul_sum]

/-- On operator-norm bounded sets a sum of vector functionals
is continuous for the L² topology. Approximate the input vectors
by algebra elements, keeping the output test vectors fixed. -/
theorem vector_closed {K : Set A} (C : ℝ)
    (bound : ∀ x ∈ K, ∀ ξ, ‖F.R x ξ‖ ≤ C * ‖ξ‖)
    {b : ℂ} (level : ∀ x ∈ K, F.vectorTrace w x = b)
    {z : A} (hz : F.v z ∈ closure (F.v '' K)) : F.vectorTrace w z = b := by
  let err (u : I → F.H) := ∑ i, ‖w i‖ * (C * ‖w i - u i‖)
  have approx (y : I → A) :
      ‖b - ∑ i, ⟪w i,F.L (y i) (F.v z)⟫_ℂ‖ ≤ err (fun i => F.v (y i)) := by
    let r (ξ : F.H) := ‖b - ∑ i, ⟪w i,F.L (y i) ξ⟫_ℂ‖
    refine closure_minimal ?_ (isClosed_le (show Continuous r by unfold r; fun_prop)
      (continuous_const (y:=err (fun i => F.v (y i))))) hz
    rintro _ ⟨x,hx,rfl⟩
    unfold r
    rw [← level x hx]
    simp only [vectorTrace,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [F.left,← F.right,← inner_sub_right,← map_sub]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (bound x hx _) (norm_nonneg _))
  let t (u : I → F.H) := ‖b - ∑ i, ⟪w i,F.R z (u i)⟫_ℂ‖
  have dense : DenseRange (fun y : I → A => fun i => F.v (y i)) :=
    DenseRange.piMap (f:=fun _ : I => ⇑F.v) (fun _ => F.dense)
  have h : t w ≤ err w := by
    refine closure_minimal ?_ (isClosed_le (show Continuous t by unfold t; fun_prop)
      (show Continuous err by unfold err; fun_prop)) (dense w)
    rintro _ ⟨y,rfl⟩
    simpa only [Set.mem_ofPred_eq,t,F.left,F.right] using approx y
  symm
  simpa [t,err,vectorTrace,sub_eq_zero] using h


theorem unique_trace (cyclic : ∀ a b, F.vectorTrace w (a*b) = F.vectorTrace w (b*a))
    (x : A) : F.vectorTrace w x = F.tr x * F.vectorTrace w 1 := by
  let φ := F.vectorTrace w
  let C := ‖F.R x‖
  let K := {z : A | F.tr z = F.tr x ∧ φ z = φ x ∧ ∀ ξ, ‖F.R z ξ‖ ≤ C * ‖ξ‖}
  have ne : K.Nonempty := ⟨x,rfl,rfl,fun ξ => (F.R x).le_opNorm ξ⟩
  have conv : Convex ℝ K := by
    rintro a ⟨ha,ua,va⟩ b ⟨hb,ub,vb⟩ r s hr hs rs
    refine ⟨?_,?_,?_⟩
    · rw [map_add,F.tr.map_smul_of_tower,F.tr.map_smul_of_tower,ha,hb,← add_smul,rs,one_smul]
    · rw [map_add,φ.map_smul_of_tower,φ.map_smul_of_tower,ua,ub,← add_smul,rs,one_smul]
    intro ξ
    rw [map_add,F.R.map_smul_of_tower,F.R.map_smul_of_tower,add_apply,smul_apply,smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs]
    exact (add_le_add (mul_le_mul_of_nonneg_left (va ξ) hr)
      (mul_le_mul_of_nonneg_left (vb ξ) hs)).trans (by rw [← add_mul,rs,one_mul])
  have stable (u : A) (hu : u ∈ unitary A) (z : A) (hz : z ∈ K) :
      u*z*star u ∈ K := by
    refine ⟨?_,?_,?_⟩
    · rw [F.cyclic,← mul_assoc,hu.1,one_mul,hz.1]
    · change F.vectorTrace w _ = _
      rw [cyclic,← mul_assoc,hu.1,one_mul]
      exact hz.2.1
    intro ξ
    rw [F.rmul,F.rmul,F.norm_right (Unitary.star_mem hu)]
    simpa only [F.norm_right hu] using hz.2.2 (F.R u ξ)
  have bd := fun z (hz : z ∈ K) => hz.2.2
  obtain ⟨c,hc⟩ := F.average ne conv stable C bd
  have eq : ⟪F.v 1,F.v (c • (1:A))⟫_ℂ = F.tr x := by
    refine closure_minimal ?_ (isClosed_eq (show Continuous (fun ξ => ⟪F.v 1,ξ⟫_ℂ) by fun_prop)
      (continuous_const (y:=F.tr x))) hc
    rintro _ ⟨z,hz,rfl⟩
    simpa only [Set.mem_ofPred_eq,F.inner,star_one,mul_one] using hz.1
  rw [F.inner,star_one,mul_one,map_smul,F.normalized,smul_eq_mul,mul_one] at eq
  have v := F.vector_closed w C bd (b:=φ x) (fun _ h => h.2.1) hc
  simpa only [map_smul,smul_eq_mul,eq] using v.symm

end Standard

end CatLib.Subfactor
