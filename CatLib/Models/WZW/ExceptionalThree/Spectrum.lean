/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:58:40 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Signs

/-! # Eigenvalues of the boson's self-crossing -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

def spectrum (a : ℂ) : I → ℂ := ![a,-a*ζ,a*ω,-a*ζ^4,-a*ζ^2,1]

private theorem split {x y : ℂ} (eq : x^2 = y^2) : ∃ a, Sign a ∧ x = a*y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with r|r
  · exact ⟨1,.inl rfl,by rw [one_mul,r]⟩
  · exact ⟨-1,.inr rfl,by rw [neg_one_mul,r]⟩

theorem seventh : (ζ^4)^2 = ζ := by
  rw [←pow_mul,show 4*2=7+1 from rfl,pow_succ,primitive_seven.pow_eq_one,one_mul]

theorem spectrum_of_trace (z : I → ℂ) (e : ∀ i, z i ^ 2 = phase i)
    (tr : ∑ i, (dim i : ℂ)*z i = dim 5) :
    ∃ a, Sign a ∧ z = spectrum a := by
  obtain ⟨a,ha,p⟩ := split (show z 0^2 = (1:ℂ)^2 by simpa [phase] using e 0)
  obtain ⟨x,hx,q⟩ := split (show z 1^2 = ζ^2 from e 1)
  obtain ⟨c,hc,r⟩ := split (show z 2^2 = ω^2 from e 2)
  obtain ⟨w,hw,s⟩ := split (show z 3^2 = (ζ^4)^2 by rw [seventh]; exact e 3)
  obtain ⟨y,hy,t⟩ := split (show z 4^2 = (ζ^2)^2 by rw [←pow_mul]; exact e 4)
  obtain ⟨b,hb,u⟩ := split (show z 5^2 = (1:ℂ)^2 by simpa [phase,Matrix.cons_val] using e 5)
  simp only [mul_one] at p u
  norm_num [Fin.sum_univ_succ,dim,Matrix.cons_val] at tr
  rw [p,q,r,s,t,u] at tr
  obtain ⟨rfl,ca,rfl,rfl,rfl⟩ := trace_signs ha hb hc hx hy hw (by linear_combination tr)
  subst c
  refine ⟨a,ha,?_⟩
  funext i
  fin_cases i
  · exact p
  · exact q
  · exact r
  · exact s
  · exact t
  · exact u

theorem spectrum_det {a : ℂ} (h : Sign a) : ∏ i, spectrum a i = -a*ω := by
  rcases h with rfl|rfl <;> norm_num [Fin.prod_univ_succ,spectrum,Matrix.cons_val]
  · linear_combination ω * primitive_seven.pow_eq_one
  · linear_combination ω * primitive_seven.pow_eq_one

def index : I → Fin 7 := ![0,6,0,3,5,0]

theorem sixth_phase (i : I) : phase i ^ 3 = ζ^(index i).val := by
  have h : (ζ^4)^3 = ζ^5 := by
    rw [←pow_mul,show 4*3 = 7+5 from rfl,pow_add,primitive_seven.pow_eq_one,one_mul]
  have w : (ω^2)^3 = 1 := by rw [pow_right_comm,primitive_three.pow_eq_one,one_pow]
  fin_cases i <;> norm_num [phase,index,Matrix.cons_val,h,w,←pow_mul]

theorem third_ne : ω^2 ≠ 1 := by
  intro e
  have n := primitive_three.pow_inj (by decide : 2<3) (by decide : 0<3)
    (e.trans (pow_zero ω).symm)
  contradiction

theorem single {i : I} (n : i ≠ 0) (m : i ≠ 5) (j : I)
    (h : phase j = phase i) : j = i := by
  have d := congrArg (· ^ 3) h
  rw [sixth_phase,sixth_phase] at d
  have a := Fin.ext (primitive_seven.pow_inj (index j).isLt (index i).isLt d)
  have p : ∀ i j, i ≠ 0 → i ≠ 5 → index j = index i → j = i ∨
      (i = 2 ∧ (j = 0 ∨ j = 5)) := by decide +kernel
  rcases p i j n m a with g|⟨rfl,g|g⟩
  · exact g
  · subst j; exact False.elim (third_ne h.symm)
  · subst j; exact False.elim (third_ne h.symm)

end CatLib.WZW.ExceptionalThree
