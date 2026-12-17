/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:28:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitGauge

/-! # Calculus of bounded limits

Arithmetic, finite sums and inversion of uniformly bounded units
pass through the valuation ring and its residue field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit.Specializes
open Filter IsLocalRing ValuedDescent
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}
    {f g : ι → k} {x y : FieldLimit U w}

theorem exists_of_bound (h : ∃ C, ∀ᶠ i in U, w (f i) ≤ C) :
    ∃ x, Specializes U w f x := by
  let a : B U w := ⟨quotient U f, (bounded_iff U w f).mpr h⟩
  exact ⟨_,a,rfl,rfl⟩

theorem bound (h : Specializes U w f x) : ∃ C, ∀ᶠ i in U, w (f i) ≤ C := by
  obtain ⟨a,ha,_⟩ := h
  apply (bounded_iff U w f).mp
  rw [ha]
  exact a.property

theorem congr (h : Specializes U w f x) (e : f =ᶠ[U] g) : Specializes U w g x := by
  obtain ⟨a,ha,hx⟩ := h
  exact ⟨a, ((quotient_eq U).mpr e).symm.trans ha,hx⟩

theorem unique (h : Specializes U w f x) (h' : Specializes U w f y) : x = y := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact congrArg (residue (B U w)) (Subtype.ext (ha.symm.trans hb))

theorem constant (U : Ultrafilter ι) (w : AbsoluteValue k ℝ≥0) (a : k) :
    Specializes U w (fun _ => a) (incl U w a) := ⟨const U w a,rfl,rfl⟩

theorem one : Specializes U w (fun _ => (1 : k)) 1 := by
  simpa only [map_one] using constant U w 1

theorem zero : Specializes U w (fun _ => (0 : k)) 0 := by
  simpa only [map_zero] using constant U w 0

theorem mul (h : Specializes U w f x) (h' : Specializes U w g y) :
    Specializes U w (fun i => f i * g i) (x * y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  refine ⟨a*b,?_,map_mul _ _ _⟩
  change quotient U (f*g) = _
  rw [map_mul,ha,hb]
  rfl

theorem add (h : Specializes U w f x) (h' : Specializes U w g y) :
    Specializes U w (fun i => f i + g i) (x + y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  refine ⟨a+b,?_,map_add _ _ _⟩
  change quotient U (f+g) = _
  rw [map_add,ha,hb]
  rfl

theorem sum {J : Type} {a : ι → J → k} {b : J → FieldLimit U w}
    (s : Finset J) (h : ∀ j ∈ s, Specializes U w (fun i => a i j) (b j)) :
    Specializes U w (fun i => ∑ j ∈ s, a i j) (∑ j ∈ s, b j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (U := U) (w := w))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h _ (Finset.mem_insert_of_mem hl))

theorem unit_limit (a : ι → kˣ)
    (h : ∃ C, ∀ᶠ i in U, w (a i).val ≤ C)
    (h' : ∃ C, ∀ᶠ i in U, w (a i).inv ≤ C) :
    ∃ b : (FieldLimit U w)ˣ, Specializes U w (fun i => (a i).val) b.val ∧
      Specializes U w (fun i => (a i).inv) b.inv := by
  obtain ⟨x,hx⟩ := exists_of_bound h
  obtain ⟨y,hy⟩ := exists_of_bound h'
  have he : x*y = 1 := (hx.mul hy).unique (by simpa using (one (U := U) (w := w)))
  exact ⟨⟨x,y,he,(mul_comm y x).trans he⟩,hx,hy⟩

end CatLib.Frobenius.UltraLimit.Specializes
