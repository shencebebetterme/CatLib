/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:57:29 +08:00
-/
module

public import CatLib.FusionRing.Grading.ReturnPeriod
public import Mathlib.Algebra.Ring.Periodic

/-! # Functions on powers constant on common constituents -/

@[expose] public section
namespace CatLib.BasedRingData
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    (hu : B.IsUnital) {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
local notation "p" => B.returnPeriod x

include hu hx in
/-- The return gcd is a period even when it is not itself a return. -/
theorem periodic_of_common {D : Type*} (f : ℕ → D) (pos : 0 < B.fpDim x)
    (h : ∀ (m n : ℕ) (i : I), B.basis.repr (x^m) i ≠ 0 →
      B.basis.repr (x^n) i ≠ 0 → f m = f n) :
    Function.Periodic f (p) := by
  have nz := B.returnPeriod_ne_zero hu hx (show x ≠ 0 by intro e; simp [e] at pos)
  let T : AddSubmonoid ℕ := {
    carrier := {n | Function.Periodic f n}
    zero_mem' := fun n => by rw [add_zero]
    add_mem' := fun {m n} hm hn t => by rw [← add_assoc,hn _,hm _] }
  have sub : {n : ℕ | B.tau (x^n) ≠ 0} ⊆ (T : Set ℕ) := by
    intro n hn m
    let d := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
    obtain ⟨u,e⟩ := hu
    change B.tau (x^n) ≠ 0 at hn
    rw [B.tau_eq_unit_coord e] at hn
    have ex : ∃ i, B.basis.repr (x^m) i ≠ 0 := by
      by_contra! w
      have z : x^m = 0 := B.basis.repr.injective (by ext i; rw [w,map_zero]; rfl)
      exact (pow_pos (show 0 < d x from pos) m).ne' (by rw [← map_pow,z,map_zero])
    obtain ⟨i,hi⟩ := ex
    exact h _ _ i (B.occurs_pow_add hx hi hn (by change B.basis.repr (B.basis i * B.basis u) i ≠ 0; rw [e,mul_one];simp)) hi
  obtain ⟨r,hr⟩ := Nat.exists_mem_closure_of_ge {n : ℕ | B.tau (x^n) ≠ 0}
  have large (n : ℕ) (hn : r ≤ n) (d : (p) ∣ n) : Function.Periodic f n :=
    (AddSubmonoid.closure_le.mpr sub) (hr n hn d)
  have le := Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero nz)
  intro n
  rw [← large _ le (dvd_mul_left _ _) (n + (p)),add_assoc,
    large _ (le.trans (Nat.le_add_left _ _)) (dvd_add dvd_rfl (dvd_mul_left _ _))]

end CatLib.BasedRingData
