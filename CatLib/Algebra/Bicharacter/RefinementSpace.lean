/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:36:02 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Gauss

/-! # Parametrizing all quadratic refinements by translation -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

open IsSymmetricBicharacter
abbrev Refinements := {q : A → ℂˣ // Refines χ q}

variable [IsNondegenerateBicharacter χ]

def shift (q : Refinements χ) (x : A) : Refinements χ :=
  ⟨fun a => χ x a * q.val a,by
    intro a b
    dsimp only
    rw [map_add_right (χ := χ),q.property a b]
    simp only [mul_assoc,mul_left_comm]⟩

theorem shift_apply (q : Refinements χ) (x a : A) :
    (shift χ q x).val a = q.val (a+x) / q.val x := by
  change χ x a * q.val a = _
  rw [q.property a x,IsSymmetricBicharacter.symm (χ := χ) a x,← mul_assoc,mul_div_cancel_right]

variable [Fintype A]

theorem shift_bijective (q : Refinements χ) : Function.Bijective (shift χ q) := by
  constructor
  · intro x y h
    apply sub_eq_zero.mp
    apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ)
    intro a
    have e : χ x a * q.val a = χ y a * q.val a := congrFun (congrArg Subtype.val h) a
    rw [map_sub_left (χ := χ),mul_right_cancel e,mul_inv_cancel]
  · intro u
    let f (x a : A) := (shift χ q x).val a / u.val a
    have nz : (∑ x, ∑ a, (f x a : ℂ)) ≠ 0 := by
      rw [Finset.sum_comm]
      have s (a : A) : (∑ x, (f x a : ℂ)) =
          (if a = 0 then (Fintype.card A : ℂ) else 0) * ((q.val a / u.val a : ℂˣ) : ℂ) := by
        change (∑ x, ((χ x a * q.val a / u.val a : ℂˣ) : ℂ)) = _
        simp only [mul_div_assoc,Units.val_mul,← Finset.sum_mul,sum_bicharacter_left_eq_ite (χ := χ)]
      simp_rw [s]
      rw [Finset.sum_eq_single 0]
      · simp [q.property.zero,u.property.zero]
      · intro a _ e; rw [ite_eq_right e,zero_mul]
      · simp
    obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    refine ⟨x,Subtype.ext (funext fun a => ?_)⟩
    have mul (b : A) : f x (a+b) = f x a * f x b := by
      unfold f
      rw [(shift χ q x).property,u.property,mul_div_mul_left_eq_div,mul_div_mul_comm]
    have s : (f x a : ℂ) * (∑ b, (f x b : ℂ)) = (1 : ℂ) * ∑ b, (f x b : ℂ) := by
      rw [one_mul,Finset.mul_sum]
      simp_rw [← Units.val_mul,← mul]
      exact Equiv.sum_comp (Equiv.addLeft a) (fun b => (f x b : ℂ))
    exact div_eq_one.mp (show f x a = 1 from Units.ext (mul_right_cancel₀ hx s))

def parameters (q : Refinements χ) := Equiv.ofBijective _ (shift_bijective χ q)

@[instance_reducible] def refinementCount : Fintype (Refinements χ) :=
  Fintype.ofEquiv A (parameters χ (Classical.indefiniteDescription _ (exists_refinement χ)))

theorem shift_sum (q : Refinements χ) (x : A) :
    ∑ a, ((shift χ q x).val a : ℂ) = (∑ a, (q.val a : ℂ)) / q.val x := by
  simp_rw [shift_apply,Units.val_div_eq_div_val,← Finset.sum_div]
  exact congrArg (· / (q.val x : ℂ)) (Equiv.sum_comp (Equiv.addRight x) (fun a => (q.val a : ℂ)))

end CatLib.Bicharacter
