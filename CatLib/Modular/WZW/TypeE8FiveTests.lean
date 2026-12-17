/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:17:27 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8DimensionRatio
public import CatLib.Modular.WZW.ProbeTests

/-! # Four tests with two possible missing summands

The determinant test annihilates the first three columns. If either
of the last two columns occurs in the residual, both must occur.
Their relative coefficients are then fixed by the Weyl dimension
product, and the weighted determinant certificate rules this out.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Five
open DynkinType CyclotomicCheck Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable (T : Five) {k : ℕ} {I : Type} [Fintype I]

private theorem minor_test (q : ℂ) (f : I → ℂ) (j : I → Fin 5)
    (ho : (1 : I → ℂ) ∈ tests f)
    (hr : (fun x => ev q (T.r (j x))) ∈ tests f)
    (hi : (fun x => ev q (T.s (j x))) ∈ tests f)
    (hp : (fun x => ev q (T.p (j x))) ∈ tests f) :
    (fun x => ev q (T.minor (j x))) ∈ tests f := by
  simpa only [minor,ev_diff,ev_times,Pi.sub_def,Pi.smul_def,smul_eq_mul,Pi.one_def,mul_one]
    using (tests f).sub_mem ((tests f).sub_mem
      ((tests f).smul_mem (ev q (wedge T.r T.s))
        ((tests f).sub_mem hp ((tests f).smul_mem (ev q (T.p 0)) ho)))
      ((tests f).smul_mem (ev q (wedge T.p T.s))
        ((tests f).sub_mem hr ((tests f).smul_mem (ev q (T.r 0)) ho))))
      ((tests f).smul_mem (ev q (wedge T.r T.p))
        ((tests f).sub_mem hi ((tests f).smul_mem (ev q (T.s 0)) ho)))

private theorem minor_top (q : ℂ) (i : Fin 5) (h : i ≠ 3) (h' : i ≠ 4) :
    ev q (T.minor i) = 0 := by
  have ht : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases ht with rfl|rfl|rfl <;> simp only [minor,wedge,ev_diff,ev_times] <;> ring

private theorem both_ne (h : T.Valid) (hg : T.Regular (v k))
    (a b : Weight E₈ k) (ha : a.val = T.target 3) (hb : b.val = T.target 4) :
    -(a.qdim : ℂ) * ev (v k) (T.minor 3) + -(b.qdim : ℂ) * ev (v k) (T.minor 4) ≠ 0 := by
  intro e
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr b.qdim_pos.ne') hg.both
  rw [combined,ev_plus,ev_shift,ev_bins,ev_bins]
  linear_combination
    -(v k ^ T.extra * factors (v k) T.den) * e -
    ev (v k) (T.minor 3) * T.ratio h a b ha hb

private theorem eliminate (h : T.Valid) (hg : T.Regular (v k))
    (f : I → ℂ) (j : I → Fin 5)
    (hj : ∀ x y, f x ≠ 0 → f y ≠ 0 → j x = j y → x = y)
    (hu : ∀ x, f x ≠ 0 → j x = 3 ∨ j x = 4 →
      ∃ a : Weight E₈ k, a.val = T.target (j x) ∧ f x = -(a.qdim : ℂ))
    (ht : (fun x => ev (v k) (T.minor (j x))) ∈ tests f) :
    ∀ x, f x ≠ 0 → j x ≠ 3 ∧ j x ≠ 4 := by
  classical
  let d (x : I) := ev (v k) (T.minor (j x))
  have only (x : I) (hx : f x ≠ 0) (hd : d x ≠ 0) :
      ∃ y, f y ≠ 0 ∧ d y ≠ 0 ∧ y ≠ x := by
    by_contra! h
    exact hd (tests_single f ht x hx h)
  have both (x y : I) (hx : f x ≠ 0) (hy : f y ≠ 0)
      (h₃ : j x = 3) (h₄ : j y = 4) : False := by
    have hxy : x ≠ y := fun e => by rw [e,h₄] at h₃; contradiction
    have eq : ∑ z ∈ ({x,y} : Finset I), f z * d z = 0 := by
      refine (sum_subset (subset_univ _) ?_).trans ht
      intro z _ hz
      by_cases e : f z = 0
      · exact mul_eq_zero_of_left e _
      exact mul_eq_zero_of_right _ (T.minor_top _ _
        (fun i => hz (by simp [hj z x e hx (i.trans h₃.symm)]))
        (fun i => hz (by simp [hj z y e hy (i.trans h₄.symm)])))
    obtain ⟨a,ha,ea⟩ := hu x hx (Or.inl h₃)
    obtain ⟨b,hb,eb⟩ := hu y hy (Or.inr h₄)
    rw [h₃] at ha
    rw [h₄] at hb
    rw [sum_pair hxy,ea,eb] at eq
    exact T.both_ne h hg a b ha hb (by simpa only [d,h₃,h₄] using eq)
  intro x hx
  constructor
  · intro h₃
    obtain ⟨y,hy,hd,ne⟩ := only x hx (by simpa only [d,h₃] using hg.third)
    apply both x y hx hy h₃
    exact by_contra fun n => hd (T.minor_top _ _ (fun i => ne (hj y x hy hx (i.trans h₃.symm))) n)
  intro h₄
  obtain ⟨y,hy,hd,ne⟩ := only x hx (by simpa only [d,h₄] using hg.fourth)
  apply both y x hy hx _ h₄
  exact by_contra fun n => hd (T.minor_top _ _ n (fun i => ne (hj y x hy hx (i.trans h₄.symm))))

theorem solve (h : T.Valid) (hk : 4 ≤ k) (hg : T.Regular (v k))
    (f : I → ℂ) (j : I → Fin 5)
    (hj : ∀ x y, f x ≠ 0 → f y ≠ 0 → j x = j y → x = y)
    (hu : ∀ x, f x ≠ 0 → j x = 3 ∨ j x = 4 →
      ∃ a : Weight E₈ k, a.val = T.target (j x) ∧ f x = -(a.qdim : ℂ))
    (ho : (1 : I → ℂ) ∈ tests f)
    (hr : (fun x => ev (v k) (T.r (j x))) ∈ tests f)
    (hi : (fun x => (ev (v k) (T.r (j x)))⁻¹) ∈ tests f)
    (hp : (fun x => ev (v k) (T.p (j x))) ∈ tests f) :
    ∀ x, f x = 0 := by
  have hs : (fun x => ev (v k) (T.s (j x))) ∈ tests f := by
    simp_rw [← T.inv_eq h]
    exact (tests f).smul_mem (v k ^ 30) hi
  have he := T.eliminate h hg f j hj hu (T.minor_test _ f j ho hr hs hp)
  let r (i : Fin 5) := ev (v k) (T.r i)
  have bound (i : Fin 5) : T.gap i < E₈.shiftedLevel k := by
    rw [shiftedLevel,dualCoxeter_E₈]
    have := h.bound i
    omega
  have inj : Function.Injective r := by
    intro i j e
    simp only [r,Five.r,ev_mono] at e
    exact h.distinct i j ((v_primitive k).pow_inj (bound i) (bound j) e)
  have hz : r 0 = 1 := by simp [r,Five.r,ev_mono,gap,h.top]
  refine tests_three f ho hr hi (u := r 1) (v := r 2)
    (hz ▸ inj.ne (show (1 : Fin 5) ≠ 0 by decide))
    (hz ▸ inj.ne (show (2 : Fin 5) ≠ 0 by decide))
    (inj.ne (by decide)) ?_ (fun x y hx hy e => hj x y hx hy (inj e))
  intro x hx
  have ht : j x = 0 ∨ j x = 1 ∨ j x = 2 := by have := he x hx; omega
  refine ⟨by rw [Five.r,ev_mono]; exact pow_ne_zero _ (v_ne_zero _),?_⟩
  change r (j x) = 1 ∨ r (j x) = r 1 ∨ r (j x) = r 2
  rcases ht with e|e|e <;> simp [e,hz]

end CatLib.WZW.TypeE8.Five
