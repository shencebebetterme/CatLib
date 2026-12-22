/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:01:32 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Braid

/-! # The summand with trivial braid action -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open Module LinearMap
open scoped Classical
set_option maxHeartbeats 1200000
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Braid
variable (p : Braid V)

theorem positive : p.z = spectrum 1 := by
  obtain ⟨f,n,a,r,k⟩ := Scott.kill p.b p.A p.D p.z p.eig 1
    (p.unique 1 (by decide) (by decide)) p.large
  obtain ⟨x,h,z⟩ := spectrum_of_trace p.z p.sq p.tr
  rcases h with e|e
  · exact e ▸ z
  have u (i j : I) (eq : p.z j = p.z i) : j = i := by
    by_cases j0 : j = 0
    · subst j
      by_cases i5 : i = 5
      · subst i; rw [z,e] at eq; norm_num [spectrum,Matrix.cons_val] at eq
      by_cases i0 : i = 0
      · exact i0.symm
      exact p.unique i i0 i5 0 eq
    by_cases j5 : j = 5
    · subst j
      by_cases i0 : i = 0
      · subst i; rw [z,e] at eq; norm_num [spectrum,Matrix.cons_val] at eq
      by_cases i5 : i = 5
      · exact i5.symm
      exact p.unique i i0 i5 5 eq
    exact (p.unique j j0 j5 i eq.symm).symm
  let c i := p.b.coord i (f (p.b i))
  have diag (i) : f (p.b i) = c i • p.b i := Scott.simple_line p.b _ _ p.z p.eig a i (u i)
  have row (i) : c i * p.b.coord 0 (p.D (p.b i)) = c 0 * p.b.coord 0 (p.D (p.b i)) := by
    rw [←Scott.coord p.b f c diag,←smul_eq_mul,←map_smul,←map_smul,←diag]
    exact congrArg (p.b.coord 0) (LinearMap.congr_fun r _)
  have zero : c 0 = 0 := by
    have j := mul_right_cancel₀ (p.row 1) (row 1)
    rw [←j]
    simp [c,k]
  exfalso
  apply n
  apply p.b.ext
  intro i
  rw [diag,mul_right_cancel₀ (p.row i) (row i),zero,zero_smul,LinearMap.zero_apply]

theorem half_apply (v : V) : p.D (p.D v) = v :=
  LinearMap.congr_fun p.half v

theorem cube_apply (v : V) : p.D (p.A (p.D (p.A (p.D (p.A v))))) = v :=
  LinearMap.congr_fun p.cube v

theorem no_third (c : ℂ)
    (e : p.A (p.D (p.b 2)) = p.D (p.b 2) + c • p.b 2) : False := by
  have v : p.A (p.b 2) = ω • p.b 2 := by
    rw [p.eig,p.positive]
    norm_num [spectrum,Matrix.cons_val]
  have t := p.cube_apply (p.b 2)
  simp only [v,map_smul,map_add,e,p.half_apply] at t
  have u := congrArg (p.b.coord 0) t
  simp only [map_smul,map_add,smul_eq_mul] at u
  have zero : p.b.coord 0 (p.b 2) = 0 := by simp
  rw [zero] at u
  have eq : ω + c^2 = 0 := by
    apply mul_left_cancel₀ (primitive_three.ne_zero (by decide))
    apply mul_right_cancel₀ (p.row 2)
    linear_combination u
  have r := congrArg (p.b.coord 2) t
  simp only [map_smul,map_add,smul_eq_mul] at r
  have one : p.b.coord 2 (p.b 2) = 1 := by simp
  rw [one] at r
  have j : ω*c = 1 := by linear_combination r - ω * p.b.coord 2 (p.D (p.b 2)) * eq
  have bad : (2:ℂ) = 0 := by
    linear_combination ω^2 * eq - (ω*c+1)*j - primitive_three.pow_eq_one
  norm_num at bad

theorem trivial_image :
    ∃ f : End ℂ V, f ≠ 0 ∧ p.D.toLinearMap*f = f*p.D.toLinearMap ∧
      ∀ v : V, p.A (f v) = f v := by
  obtain ⟨f,n,a,r,k,g,l⟩ := p.reduced
  refine ⟨f,n,r,?_⟩
  have off (i : I) (u : i ≠ 0) (w : i ≠ 5) (kill : f (p.b i) = 0)
      (v : V) : p.b.repr (f v) i = 0 := by
    have h : (p.b.coord i).comp f = 0 := by
      apply p.b.ext
      intro j
      by_cases e : j = i
      · rw [comp_apply,e,kill,map_zero,LinearMap.zero_apply]
      exact Scott.entry_zero p.b _ _ p.z p.eig a j i (fun eq => e (p.unique i u w j eq.symm))
    exact LinearMap.congr_fun h v
  have shape (v : V) : f v = p.b.repr (f v) 0 • p.b 0 +
      (p.b.repr (f v) 2 • p.b 2 + p.b.repr (f v) 5 • p.b 5) := by
    have t := p.b.sum_repr (f v)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_one] at t
    simpa [off 1 (by decide) (by decide) k v,off 3 (by decide) (by decide) g v,
      off 4 (by decide) (by decide) l v] using t.symm
  have form (v) : ∃ c : ℂ, p.A (f v) = f v + c • p.b 2 := by
    refine ⟨(ω-1)*p.b.repr (f v) 2,?_⟩
    have h₀ : p.A (p.b 0) = p.b 0 := by rw [p.eig,p.positive]; simp [spectrum]
    have h₂ : p.A (p.b 2) = ω • p.b 2 := by
      rw [p.eig,p.positive]; norm_num [spectrum,Matrix.cons_val]
    have h₅ : p.A (p.b 5) = p.b 5 := by
      rw [p.eig,p.positive]; norm_num [spectrum,Matrix.cons_val]
    conv_lhs => rw [shape v]
    rw [map_add,map_add,map_smul,map_smul,map_smul,h₀,h₂,h₅]
    conv_rhs => lhs; rw [shape v]
    module
  intro v
  obtain ⟨c,h⟩ := form v
  by_cases e : c = 0
  · simpa [e] using h
  let x := c⁻¹ • (p.A v - v)
  have fx : f x = p.b 2 := by
    have fa : f (p.A v) = p.A (f v) := (LinearMap.congr_fun a _).symm
    unfold x
    rw [map_smul,map_sub,fa,h,add_sub_cancel_left,inv_smul_smul₀ e]
  obtain ⟨d,t⟩ := form (p.D x)
  rw [show f (p.D x) = p.D (f x) from (LinearMap.congr_fun r _).symm,fx] at t
  exact False.elim (p.no_third d t)

theorem fixed : ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧
    p.D (x • p.b 0 + y • p.b 5) = x • p.b 0 + y • p.b 5 := by
  obtain ⟨f,n,r,a⟩ := p.trivial_image
  obtain ⟨v,h⟩ := DFunLike.ne_iff.mp n
  change f v ≠ 0 at h
  have u (v) : p.A (p.D (f v)) = p.D (f v) := by
    rw [show p.D (f v) = f (p.D v) from LinearMap.congr_fun r _,a]
  have t := p.cube_apply (f v)
  rw [a,u,p.half_apply,a] at t
  have z (i : I) (n : i ≠ 0) (m : i ≠ 5) : p.b.repr (f v) i = 0 := by
    have e := Scott.coord p.b p.A.toLinearMap p.z p.eig i (f v)
    change p.b.coord i (p.A (f v)) = _ at e
    rw [a] at e
    have w : p.z i ≠ 1 := by
      intro g
      exact n (p.unique i n m 0 (by rw [g,p.positive]; rfl)).symm
    exact (mul_eq_zero.mp ((sub_mul (p.z i) 1 _).trans
      (sub_eq_zero.mpr (e.symm.trans (one_mul _).symm)))).resolve_left (sub_ne_zero.mpr w)
  have e : p.b.repr (f v) 0 • p.b 0 + p.b.repr (f v) 5 • p.b 5 = f v := by
    have k := p.b.sum_repr (f v)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_one] at k
    simpa [z 1 (by decide) (by decide),z 2 (by decide) (by decide),
      z 3 (by decide) (by decide),z 4 (by decide) (by decide)] using k
  refine ⟨p.b.repr (f v) 0,p.b.repr (f v) 5,?_,?_,by rw [e,t]⟩
  · intro g
    rw [g,zero_smul,zero_add] at e
    have j := congrArg (p.b.coord 0) t
    rw [←e,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      show p.b.coord 0 (p.b 5) = 0 by simp,mul_zero] at j
    apply h
    rw [←e,(mul_eq_zero.mp j).resolve_right (p.row 5),zero_smul]
  · intro g
    rw [g,zero_smul,add_zero] at e
    have j := congrArg (p.b.coord 1) t
    rw [←e,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      show p.b.coord 1 (p.b 0) = 0 by simp,mul_zero] at j
    apply h
    rw [←e,(mul_eq_zero.mp j).resolve_right p.col,zero_smul]

end Braid
end CatLib.WZW.ExceptionalThree
