/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:08:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectiveBounds
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Clearing homogeneous denominators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k K F I : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    {w : I → K} {v : I → F} {x : K} {d m : ℕ}
open MvPolynomial

theorem clear_forms (hw : ∀ i, w i ≠ 0) {i : I} (h : x ∈ affine k w i) :
    ∃ m : ℕ, x * w i ^ m ∈ forms k w m := by
  induction h using Algebra.adjoin_induction with
  | mem _ u =>
    obtain ⟨j,rfl⟩ := u
    refine ⟨1,?_⟩
    rw [pow_one,div_mul_cancel₀ _ (hw i),forms,pow_one]
    exact Submodule.subset_span (mem_range_self _)
  | algebraMap c => exact ⟨0,by simp [forms]⟩
  | add x y _ _ p q =>
    obtain ⟨m,hm⟩ := p
    obtain ⟨n,hn⟩ := q
    refine ⟨m+n,?_⟩
    rw [add_mul,pow_add,← mul_assoc,mul_comm (w i ^ m),← mul_assoc]
    exact add_mem (form_mul_coord hm i n)
      (by rw [Nat.add_comm m]; exact form_mul_coord hn i m)
  | mul x y _ _ p q =>
    obtain ⟨m,hm⟩ := p
    obtain ⟨n,hn⟩ := q
    exact ⟨m+n,by rw [pow_add,mul_mul_mul_comm]; exact form_mul hm hn⟩

theorem clear_coord (hw : ∀ i, w i ≠ 0) {i : I} (h : x / w i ^ d ∈ affine k w i) :
    ∃ m : ℕ, ∃ P : MvPolynomial I k, P.IsHomogeneous (m+d) ∧ aeval w P = x * w i ^ m := by
  obtain ⟨m,hm⟩ := clear_forms hw h
  have t := form_mul_coord hm i d
  rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero d (hw i)),← eval_forms] at t
  exact ⟨m,t⟩

theorem cancel_coord {i : I} {P : MvPolynomial I k}
    (h : (P * X i ^ m).IsHomogeneous (d+m)) : P.IsHomogeneous d := by
  intro a e
  have u := h (d := a + Finsupp.single i m) (by
    rw [X_pow_eq_monomial,coeff_mul_monomial,mul_one]
    exact e)
  simpa [Finsupp.weight_single] using u

/-- A rational section represented by a homogeneous fraction on two distinct standard
charts has a homogeneous polynomial representative. -/
theorem two_charts {i j : I} (ij : i ≠ j)
    (inj : Injective (aeval v : MvPolynomial I k →ₐ[k] F))
    {b : F} {q : ℕ} {P Q : MvPolynomial I k} (hp : P.IsHomogeneous (m+d))
    (ep : aeval v P = b * v i ^ m) (eq : aeval v Q = b * v j ^ q)
    (e : aeval w P = x * w i ^ m) (hw : w i ≠ 0) :
    x ∈ forms k w d := by
  have u : P * X j ^ q = Q * X i ^ m := by
    apply inj
    simp only [map_mul,map_pow,aeval_X,ep,eq]
    exact mul_right_comm _ _ _
  have pr : Prime (X i : MvPolynomial I k) := X_prime
  have dv := pr.pow_dvd_of_dvd_mul_right m
    (show ¬ (X i : MvPolynomial I k) ∣ X j ^ q from fun h => ij (X_dvd_X.mp (pr.dvd_of_dvd_pow h)))
    (show X i ^ m ∣ P * X j ^ q from by rw [u]; exact dvd_mul_left _ _)
  obtain ⟨A,rfl⟩ := dv
  rw [mul_comm,Nat.add_comm m] at hp
  rw [map_mul,map_pow,aeval_X,mul_comm] at e
  rw [← eval_forms]
  exact ⟨A,cancel_coord hp,mul_right_cancel₀ (pow_ne_zero m hw) e⟩

def Witness (k : Type) [Field k] [Algebra k K] [Algebra k F]
    (v : I → F) (w : I → K) (i : I) (d : ℕ) (b : F) (x : K) : Prop :=
  ∃ m : ℕ, ∃ P : MvPolynomial I k, P.IsHomogeneous (m+d) ∧
    aeval v P = b * v i ^ m ∧ aeval w P = x * w i ^ m

variable {i : I} {b c : F} {y : K}

theorem Witness.add (h : Witness k v w i d b x) (g : Witness k v w i d c y) :
    Witness k v w i d (b+c) (x+y) := by
  obtain ⟨m,P,hP,eP,tP⟩ := h
  obtain ⟨q,Q,hQ,eQ,tQ⟩ := g
  refine ⟨m+q,P * X i ^ q + Q * X i ^ m,?_,?_,?_⟩
  · exact (show (P * X i ^ q).IsHomogeneous (m+q+d) by
      rw [Nat.add_right_comm]; exact hP.mul (isHomogeneous_X_pow _ _)).add (by
        rw [Nat.add_comm m q,Nat.add_right_comm]; exact hQ.mul (isHomogeneous_X_pow _ _))
  · simp only [map_mul,map_add,map_pow,aeval_X,eP,eQ,pow_add]; ring
  simp only [map_mul,map_add,map_pow,aeval_X,tP,tQ,pow_add]; ring

theorem Witness.form {j : I} (ij : i ≠ j)
    (inj : Injective (aeval v : MvPolynomial I k →ₐ[k] F))
    (h : Witness k v w i d b x) (g : Witness k v w j d b x) (hw : w i ≠ 0) :
    x ∈ forms k w d := by
  obtain ⟨_,P,hP,eP,tP⟩ := h
  obtain ⟨_,Q,_,eQ,_⟩ := g
  exact two_charts ij inj hP eP eQ tP hw

end CatLib.Frobenius.External.Companion.Specialization
