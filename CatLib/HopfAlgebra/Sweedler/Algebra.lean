/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:27:15 +08:00
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Sweedler's four-dimensional algebra in coordinates 1, g, x, xg -/

@[expose] public section
noncomputable section
namespace CatLib
def Sweedler (k : Type*) := k × k × k × k

namespace Sweedler
variable {k : Type*} [Field k]
instance : AddCommGroup (Sweedler k) := inferInstanceAs (AddCommGroup (k × k × k × k))
instance : Module k (Sweedler k) := inferInstanceAs (Module k (k × k × k × k))
instance : FiniteDimensional k (Sweedler k) :=
  inferInstanceAs (FiniteDimensional k (k × k × k × k))

theorem dimension : Module.finrank k (Sweedler k) = 4 := by
  change Module.finrank k (k × k × k × k) = _
  simp [Module.finrank_prod]

def mk (a b c d : k) : Sweedler k := (a,b,c,d)

omit [Field k] in
@[simp] theorem mk_eq {a b c d e f h i : k} :
    mk a b c d = mk e f h i ↔ a=e ∧ b=f ∧ c=h ∧ d=i := by
  change ((a,b,c,d) : k × k × k × k) = (e,f,h,i) ↔ _
  simp

@[simp] theorem add_mk (a b c d e f h i : k) :
    mk a b c d + mk e f h i = mk (a+e) (b+f) (c+h) (d+i) := rfl

@[simp] theorem smul_mk (r a b c d : k) :
    r • mk a b c d = mk (r*a) (r*b) (r*c) (r*d) := rfl

theorem zero_eq : (0 : Sweedler k) = mk 0 0 0 0 := rfl

instance : One (Sweedler k) := ⟨mk 1 0 0 0⟩

theorem one_eq : (1 : Sweedler k) = mk 1 0 0 0 := rfl

instance : Mul (Sweedler k) := ⟨fun ⟨a,b,c,d⟩ ⟨e,f,h,i⟩ =>
  mk (a*e+b*f) (a*f+b*e) (a*h-b*i+c*e+d*f) (a*i-b*h+c*f+d*e)⟩

@[simp] theorem mul_mk (a b c d e f h i : k) :
    mk a b c d * mk e f h i =
      mk (a*e+b*f) (a*f+b*e) (a*h-b*i+c*e+d*f) (a*i-b*h+c*f+d*e) := rfl

omit [Field k] in
@[elab_as_elim] theorem cases {motive : Sweedler k → Prop} (z : Sweedler k)
    (f : ∀ a b c d, motive (mk a b c d)) : motive z := by
  obtain ⟨a,b,c,d⟩ := z
  exact f a b c d

instance : Ring (Sweedler k) where
  __ := (inferInstance : AddCommGroup (Sweedler k))
  one_mul z := by cases z using cases; simp [one_eq]
  mul_one z := by cases z using cases; simp [one_eq]
  zero_mul z := by cases z using cases; simp [zero_eq]
  mul_zero z := by cases z using cases; simp [zero_eq]
  left_distrib a b c := by
    cases a using cases; cases b using cases; cases c using cases
    simp only [add_mk,mul_mk,mk_eq]; exact ⟨by ring,by ring,by ring,by ring⟩
  right_distrib a b c := by
    cases a using cases; cases b using cases; cases c using cases
    simp only [add_mk,mul_mk,mk_eq]; exact ⟨by ring,by ring,by ring,by ring⟩
  mul_assoc a b c := by
    cases a using cases; cases b using cases; cases c using cases
    simp only [mul_mk,mk_eq]; exact ⟨by ring,by ring,by ring,by ring⟩

instance : Algebra k (Sweedler k) := Algebra.ofModule' (by
  intro r z; cases z using cases; simp [one_eq]) (by
  intro r z; cases z using cases; simp [one_eq,mul_comm])

variable (k)
def g : Sweedler k := mk 0 1 0 0
def x : Sweedler k := mk 0 0 1 0
def y : Sweedler k := mk 0 0 0 1

@[simp] theorem gg : g k * g k = 1 := by simp [g,one_eq]
@[simp] theorem xx : x k * x k = 0 := by simp [x,zero_eq]
@[simp] theorem xg : x k * g k = y k := by simp [x,g,y]
@[simp] theorem gx : g k * x k = -y k := by
  rw [eq_neg_iff_add_eq_zero]; simp [x,g,y,zero_eq]
@[simp] theorem yg : y k * g k = x k := by simp [x,g,y]
@[simp] theorem yx : y k * x k = 0 := by simp [x,y,zero_eq]

theorem no_inner_inverse : ¬∃ z, x k * z * x k = x k := by
  rintro ⟨z,h⟩
  cases z using cases
  simp [x] at h

theorem center_scalar [CharZero k] (z : Sweedler k) (hz : ∀ w, z*w=w*z) :
    ∃ a : k, z = a • (1 : Sweedler k) := by
  cases z using cases
  rename_i a b c d
  have t := hz (g k)
  have u := hz (x k)
  simp [g] at t
  simp [x] at u
  refine ⟨a,?_⟩
  simp [one_eq]
  grind

theorem expansion (a b c d : k) :
    mk a b c d = a • (1 : Sweedler k) + b • g k + c • x k + d • y k := by
  simp [one_eq,g,x,y]

@[elab_as_elim] theorem induction {motive : Sweedler k → Prop} (z : Sweedler k)
    (one : motive 1) (group : motive (g k)) (skew : motive (x k)) (both : motive (y k))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (c : k) a, motive a → motive (c • a)) : motive z := by
  cases z using cases
  rw [expansion]
  exact add _ _ (add _ _ (add _ _ (smul _ _ one) (smul _ _ group)) (smul _ _ skew)) (smul _ _ both)

end Sweedler
end CatLib
