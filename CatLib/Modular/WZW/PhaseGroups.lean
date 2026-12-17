/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:37:27 +08:00
-/
module

public import CatLib.Modular.WZW.PhaseTests

/-! # A second probe on a repeated eigenvalue

The first two tests separate one point from a group on the other
endpoint of the arc. A third test distinguishes the two possible
members of that group. Any of the three sets can be empty.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open scoped Classical
variable {I : Type} [Fintype I] (f r : I → ℂ)

theorem tests_sub_const (ho : (1 : I → ℂ) ∈ tests f) (hr : r ∈ tests f) (c : ℂ) :
    (fun x => r x - c) ∈ tests f := by
  simpa only [Pi.sub_def, Pi.smul_def, smul_eq_mul, Pi.one_def,mul_one] using
    (tests f).sub_mem hr ((tests f).smul_mem c ho)

theorem tests_groups (g : I → ℂ) (ho : (1 : I → ℂ) ∈ tests f) (hr : r ∈ tests f)
    (hg : g ∈ tests f) (t : ℂ) (P Q : I → Prop)
    (hs : ∀ x, f x ≠ 0 → r x = t → P x ∨ Q x)
    (single : ∀ x y, f x ≠ 0 → f y ≠ 0 → r x ≠ t → r y ≠ t → x = y)
    (hp : ∀ x y, P x → P y → x = y) (hq : ∀ x y, Q x → Q y → x = y)
    (sep : ∀ x y, P x → Q y → g x ≠ g y) (x : I) : f x = 0 := by
  have hd (y : I) (hy : f y ≠ 0) : r y = t := by
    by_contra hn
    exact sub_ne_zero.mpr hn (tests_single f (tests_sub_const f r ho hr t) y hy
      (fun w hw hn' => single w y hw hy (sub_ne_zero.mp hn') hn))
  have hb (y : I) (hy : f y ≠ 0) : P y ∨ Q y := hs y hy (hd y hy)
  by_contra hx
  by_cases h : ∀ y, f y ≠ 0 → y = x
  · exact one_ne_zero (tests_single f ho x hx fun y hy _ => h y hy)
  push Not at h
  obtain ⟨y,hy,hne⟩ := h
  have diff : g x ≠ g y := by
    rcases hb x hx with h₁|h₁ <;> rcases hb y hy with h₂|h₂
    · exact (hne (hp _ _ h₂ h₁)).elim
    · exact sep _ _ h₁ h₂
    · exact (sep _ _ h₂ h₁).symm
    exact (hne (hq _ _ h₂ h₁)).elim
  apply sub_ne_zero.mpr diff
  apply tests_single f (tests_sub_const f g ho hg (g y)) x hx
  intro w hw hn
  have hwy : w ≠ y := fun e => hn (by rw [e,sub_self])
  rcases hb w hw with hw'|hw' <;> rcases hb y hy with hy'|hy'
  · exact (hwy (hp _ _ hw' hy')).elim
  · exact hp _ _ hw' ((hb x hx).resolve_right fun h' => hne (hq _ _ hy' h'))
  · exact hq _ _ hw' ((hb x hx).resolve_left fun h' => hne (hp _ _ hy' h'))
  exact (hwy (hq _ _ hw' hy')).elim

end CatLib.WZW
