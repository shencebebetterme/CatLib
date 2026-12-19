/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:18:23 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Realization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Recognizing the group and associator from the two coset formulas -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Group J] {ξ : J → J → J → A} {φ : B → B → B → A}

theorem gauge_comp {j v : B → B → A} {τ : B → B → B → A}
    (h : IsAssociatorGauge φ θ j) (l : IsAssociatorGauge θ τ v) (a : J ≃* B) :
    IsAssociatorGauge (fun x y z => φ (a x) (a y) (a z))
      (fun x y z => τ (a x) (a y) (a z)) (fun x y => j (a x) (a y) * v (a x) (a y)) := by
  intro x y z
  dsimp only
  rw [h,l]
  apply Additive.ofMul.injective
  simp only [associatorCoboundary,map_mul,ofMul_mul,ofMul_div]
  abel

theorem gauge_iff {ρ σ : J → J → J → A} {j : J → J → A}
    (h : IsAssociatorGauge ρ σ j) :
    AssociatorCohomologous ξ σ ↔ AssociatorCohomologous ξ ρ := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun x y => v x y / j x y,fun x y z => ?_⟩
    rw [hv,h]
    apply Additive.ofMul.injective
    simp only [associatorCoboundary,ofMul_mul,ofMul_div]
    abel
  rintro ⟨v,hv⟩
  exact ⟨_,gauge_comp hv h (MulEquiv.refl _)⟩

namespace Data
variable (t : Data π q ω θ) (u : Section π) (s : Section q) (p : Function.Bijective t.pairing)

include p in
theorem recognition {w : B → B → A} (e : IsAssociatorGauge φ θ w) :
    (t.input u s).Presents ξ ↔
      ∃ a : J ≃* B, AssociatorCohomologous ξ (fun x y z => φ (a x) (a y) (a z)) := by
  let f := t.coordinates u s p
  have mul (a b : B) : f (a*b) = (t.input u s).multiply (f a) (f b) :=
    t.coordinates_mul u s p a b
  have test (a : J ≃* B) :
      AssociatorCohomologous ξ (fun x y z =>
        (t.input u s).varpi (f (a x)) (f (a y)) (f (a z))) ↔
      AssociatorCohomologous ξ (fun x y z => φ (a x) (a y) (a z)) :=
    gauge_iff (gauge_comp e (t.varpi_gauge u s) a)
  constructor
  · rintro ⟨b,hb,h⟩
    let a : J ≃* B := {
      toEquiv := b.trans f.symm
      map_mul' x y := by
        apply f.injective
        change f (f.symm (b (x*y))) = f (f.symm (b x) * f.symm (b y))
        rw [mul,f.apply_symm_apply,f.apply_symm_apply,f.apply_symm_apply,hb] }
    refine ⟨a,(test a).mp ?_⟩
    have c (x : J) : f (a x) = b x := f.apply_symm_apply _
    simp only [c]
    exact h
  rintro ⟨a,h⟩
  exact ⟨a.toEquiv.trans f,fun x y => (congrArg f (map_mul a x y)).trans (mul _ _),
    (test a).mpr h⟩

end Data

end CatLib.Naidu
