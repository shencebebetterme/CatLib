/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:07:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PathCoefficients

/-! # Eventual bounds on both recoupling matrices in the moving frames -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple Filter
variable {d : FusionTree I × FusionTree I → ℕ} {w : AbsoluteValue k ℝ≥0}
    (l : ℕ → Lattice k P.line d) (b : ℕ → Bases N k)
    (hb : ∀ n, Normalized (b n))
    (hr : StageBounds (fun n => (l n).sizes w))
    (hv : VertexBounds (fun n => (l n).sizes w) (fun n => vertices P (b n)))


omit [IsAlgClosed k] in
theorem bounded_zero (x y : FusionTree I) :
    Bounded (fun n => (l n).sizes w) x y (fun _ => 0) := by
  refine ⟨0,Eventually.of_forall fun n => ?_⟩
  exact le_of_eq (CoordinateExtension.norm_zero w _ (l n x y) (fun _ => rfl))

include hv in
theorem enter_bound (a t c : I) (i : M) :
    Bounded (fun n => (l n).sizes w) (leaf c) (node (leaf a) (leaf t))
      (fun n => enter P (b n) a t c i) := by
  by_cases h : N.allows a t c i
  · simp only [enter,dite_eq_left h]
    exact (hv a t c ⟨i,h⟩).1
  · simp only [enter,dite_eq_right h]
    exact bounded_zero P l _ _

include hv in
theorem leave_bound (a t c : I) (i : M) :
    Bounded (fun n => (l n).sizes w) (node (leaf a) (leaf t)) (leaf c)
      (fun n => leave P (b n) a t c i) := by
  by_cases h : N.allows a t c i
  · simp only [leave,dite_eq_left h]
    exact (hv a t c ⟨i,h⟩).2
  · simp only [leave,dite_eq_right h]
    exact bounded_zero P l _ _

def AssocBounds (r : ℕ → Sizes P.line) := ∀ a t c,
    Bounded r (node (node (leaf a) (leaf t)) (leaf c))
      (node (leaf a) (node (leaf t) (leaf c)))
      (fun _ => (α_ (P.line a) (P.line t) (P.line c)).hom) ∧
    Bounded r (node (leaf a) (node (leaf t) (leaf c)))
      (node (node (leaf a) (leaf t)) (leaf c))
      (fun _ => (α_ (P.line a) (P.line t) (P.line c)).inv)

variable (ha : AssocBounds P (fun n => (l n).sizes w)) (a t c z : I) (x y : Path I M)
include hr hv hb ha

theorem forward_bound :
    ∃ D, ∀ᶠ n in atTop, w ((gauge (b n) • P.data).F a t c z x y) ≤ D := by
  by_cases h : N.rightValid a t c z y
  · have h₁ : Bounded (fun n => (l n).sizes w) (leaf a) (leaf a) (fun _ => 𝟙 _) :=
      ⟨1,hr.id _⟩
    have h₂ : Bounded (fun n => (l n).sizes w) (leaf c) (leaf c) (fun _ => 𝟙 _) :=
      ⟨1,hr.id _⟩
    obtain ⟨D,hD⟩ := coefficient_bound l hr
      ((enter_bound P l b hv x.1 c z x.2.2).comp
        ((enter_bound P l b hv a t x.1 x.2.1).tensor h₂ hr) hr)
      (ha a t c).1
      ((h₁.tensor (leave_bound P l b hv t c y.1 y.2.1) hr).comp
        (leave_bound P l b hv a y.1 z y.2.2) hr)
    refine ⟨D,hD.mono fun n hn => ?_⟩
    rw [← forward_coeff P a t c z (b n) (hb n) x y h]
    exact hn
  · refine ⟨0,Eventually.of_forall fun n => ?_⟩
    have he : (gauge (b n) • P.data).F a t c z x y = 0 := by
      by_contra hn
      exact h ((gauge (b n) • P.data).supportF a t c z x y hn).2
    rw [he,map_zero]

theorem backward_bound :
    ∃ D, ∀ᶠ n in atTop, w ((gauge (b n) • P.data).G a t c z x y) ≤ D := by
  by_cases h : N.leftValid a t c z x
  · have h₁ : Bounded (fun n => (l n).sizes w) (leaf a) (leaf a) (fun _ => 𝟙 _) :=
      ⟨1,hr.id _⟩
    have h₂ : Bounded (fun n => (l n).sizes w) (leaf c) (leaf c) (fun _ => 𝟙 _) :=
      ⟨1,hr.id _⟩
    obtain ⟨D,hD⟩ := coefficient_bound l hr
      ((enter_bound P l b hv a y.1 z y.2.2).comp
        (h₁.tensor (enter_bound P l b hv t c y.1 y.2.1) hr) hr)
      (ha a t c).2
      (((leave_bound P l b hv a t x.1 x.2.1).tensor h₂ hr).comp
        (leave_bound P l b hv x.1 c z x.2.2) hr)
    refine ⟨D,hD.mono fun n hn => ?_⟩
    rw [← backward_coeff P a t c z (b n) (hb n) x y h]
    exact hn
  · refine ⟨0,Eventually.of_forall fun n => ?_⟩
    have he : (gauge (b n) • P.data).G a t c z x y = 0 := by
      by_contra hn
      exact h ((gauge (b n) • P.data).supportG a t c z x y hn).1
    rw [he,map_zero]

end CatLib.Frobenius.BraidCoordinates
