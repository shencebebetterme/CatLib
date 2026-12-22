/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:40:07 +08:00
-/
module

public import CatLib.Topology.LensSpace.Quotient
public import Mathlib.Tactic.FieldSimp

/-! # Framing one gives the unit sphere in complex two-space -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


/-- Present the same space by a second compact quotient. -/
def identify {Y : Type} [TopologicalSpace Y] [T2Space Y] (n : ℕ) (f : Solid → Y)
    (c : Continuous f) (s : Function.Surjective f)
    (h : ∀ p q, f p = f q ↔ project n p = project n q) : Space n ≃ₜ Y := by
  let g (x : Space n) := f ((quotient n).surjective x).choose
  have eq (p : Solid) : g (project n p) = f p :=
    (h _ _).mpr ((quotient n).surjective _).choose_spec
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact ((((quotient n).surjective x).choose_spec).symm.trans
        ((h _ _).mp e)).trans ((quotient n).surjective y).choose_spec
    intro y
    obtain ⟨p,rfl⟩ := s y
    exact ⟨project n p,eq p⟩
  have cont : Continuous g :=
    (quotient n).continuous_iff.mpr (by rw [show g ∘ project n = f from funext eq]; exact c)
  let : CompactSpace (Space n) := isCompact_iff_compactSpace.mp (isCompact_range
    (show Continuous (coordinates n) from continuous_subtype_val.comp (continuous_project n)))
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g bij) cont

abbrev ThreeSphere := {p : ℂ × ℂ // ‖p.1‖^2 + ‖p.2‖^2 = 1}
abbrev TwoSphere := {p : ℂ × ℝ // ‖p.1‖^2 + p.2^2 = 1}

def height (z : Disk) : ℝ := Real.sqrt (1 - ‖z.val‖^2)

theorem sq_height (z : Disk) : height z ^ 2 = 1 - ‖z.val‖^2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg z.val,mem_closedBall_zero_iff.mp z.property])

theorem height_zero (z : Disk) : height z = 0 ↔ ‖z.val‖ = 1 := by
  have h := sq_height z
  constructor <;> intro e <;> nlinarith [norm_nonneg z.val]

theorem norm_height (z : Disk) : ‖(height z : ℂ)‖ = height z := by
  rw [Complex.norm_real,Real.norm_eq_abs,height,abs_of_nonneg (Real.sqrt_nonneg _)]

def sphereMap (p : Solid) : ThreeSphere :=
  ⟨(p.1.val / (p.2:ℂ),(height p.1 : ℂ) * p.2),by
    simp [sq_height]⟩

theorem sphere_fibers (p q : Solid) :
    sphereMap p = sphereMap q ↔ project 1 p = project 1 q := by
  rw [fibers,Subtype.ext_iff]
  simp only [sphereMap,Prod.mk.injEq,pow_one]
  constructor
  · rintro ⟨e,h⟩
    have v : ‖p.1.val‖ = ‖q.1.val‖ := by simpa using congrArg norm e
    by_cases z : height p.1 = 0
    · exact .inr ⟨(height_zero _).mp z,v.symm.trans ((height_zero _).mp z),e⟩
    have a : height q.1 = height p.1 := by unfold height; rw [v]
    rw [a] at h
    have t := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr z) h
    rw [t] at e
    exact .inl (Prod.ext (Subtype.ext ((div_left_inj' (Circle.coe_ne_zero q.2)).mp e)) (Circle.ext t))
  rintro (rfl|⟨a,b,e⟩)
  · exact ⟨rfl,rfl⟩
  simp [e,(height_zero _).mpr a,(height_zero _).mpr b]

theorem sphere_onto : Function.Surjective sphereMap := by
  rintro ⟨⟨z,w⟩,h⟩
  change ‖z‖^2 + ‖w‖^2 = 1 at h
  let t := Circle.exp (Complex.arg w)
  let a : Disk := ⟨z*t,mem_closedBall_zero_iff.mpr (by simp; nlinarith [sq_nonneg ‖w‖])⟩
  have e : ‖a.val‖ = ‖z‖ := by simp [a]
  have b : height a = ‖w‖ := by
    rw [height,e,show 1 - ‖z‖ ^ 2 = ‖w‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨(a,t),Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact mul_div_cancel_right₀ _ (Circle.coe_ne_zero t)
  change (height a:ℂ)*t = w
  rw [b]
  exact Complex.norm_mul_exp_arg_mul_I w

def one : Space 1 ≃ₜ ThreeSphere :=
  identify 1 sphereMap (by
    unfold sphereMap height
    apply Continuous.subtype_mk
    exact Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => Circle.coe_ne_zero x.2))
      (by fun_prop)) sphere_onto sphere_fibers

end CatLib.LensSpace.Geometry
