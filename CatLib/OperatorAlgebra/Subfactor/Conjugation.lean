/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:15:13 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Standard
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # Unitary conjugation and central vectors in a finite factor -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Standard
variable {A : Type} [CStarAlgebra A] (F : Standard A)

theorem lmul (x y : A) (ξ : F.H) : F.L (x*y) ξ = F.L x (F.L y ξ) := by
  suffices h : ⇑(F.L (x*y)) = fun z => F.L x (F.L y z) from congrFun h ξ
  exact F.ext (by fun_prop) (by fun_prop) fun z => by simp [F.left,mul_assoc]

theorem lone (ξ : F.H) : F.L 1 ξ = ξ := by
  suffices h : ⇑(F.L 1) = id from congrFun h ξ
  exact F.ext (by fun_prop) (by fun_prop) fun z => by simp [F.left]

theorem norm_right {u : A} (hu : u ∈ unitary A) (ξ : F.H) : ‖F.R u ξ‖ = ‖ξ‖ := by
  have e : ⟪F.R u ξ,F.R u ξ⟫_ℂ = ⟪ξ,ξ⟫_ℂ := by
    rw [← adjoint_inner_right,F.adjR,← F.rmul,hu.2,F.rone]
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),norm_eq_sqrt_re_inner (𝕜:=ℂ) ξ,e]

theorem norm_left {u : A} (hu : u ∈ unitary A) (ξ : F.H) : ‖F.L u ξ‖ = ‖ξ‖ := by
  have e : ⟪F.L u ξ,F.L u ξ⟫_ℂ = ⟪ξ,ξ⟫_ℂ := by
    rw [← adjoint_inner_right,F.adjL,← F.lmul,hu.1,F.lone]
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),norm_eq_sqrt_re_inner (𝕜:=ℂ) ξ,e]

theorem central (ξ : F.H)
    (h : ∀ u ∈ unitary A, F.L u (F.R (star u) ξ) = ξ) :
    ∀ a, F.L a ξ = F.R a ξ := by
  intro a
  have ha : a ∈ Submodule.span ℂ (unitary A : Set A) := by rw [CStarAlgebra.span_unitary]; trivial
  induction ha using Submodule.span_induction with
  | mem u hu =>
    have e := congrArg (F.R u) (h u hu)
    rw [← F.commute,← F.rmul,hu.1,F.rone] at e
    exact e
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a u _ hu => simp [hu]

theorem scalar (ξ : F.H)
    (h : ∀ u ∈ unitary A, F.L u (F.R (star u) ξ) = ξ)
    (b : ∃ C : ℝ, ∀ y, ‖F.L y ξ‖ ≤ C * ‖F.v y‖) : ∃ c : ℂ, ξ = F.v (c • (1:A)) := by
  have e := F.central ξ h
  simp_rw [e] at b
  obtain ⟨x,rfl⟩ := F.bounded ξ b
  obtain ⟨c,rfl⟩ := F.center x fun a => F.faithful (by rw [← F.left,← F.right,e])
  exact ⟨c,rfl⟩

end Standard

end CatLib.Subfactor
