/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:32:16 +08:00
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-! # A solid torus with a circle of boundary identifications -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


abbrev Disk := closedBall (0 : ℂ) 1
abbrev Solid := Disk × Circle

def polar (r : Set.Icc (0:ℝ) 1) (a : Circle) : Disk :=
  ⟨(r.val : ℂ) * a,mem_closedBall_zero_iff.mpr (by
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.property.1]
    exact r.property.2)⟩

@[simp] theorem radius (r : Set.Icc (0:ℝ) 1) (a : Circle) :
    ‖(polar r a).val‖ = r.val := by
  simp [polar,abs_of_nonneg r.property.1]

def rim (a : Circle) : Disk := ⟨a,mem_closedBall_zero_iff.mpr (by simp)⟩
@[simp] theorem radius_rim (a : Circle) : ‖(rim a).val‖ = 1 := Circle.norm_coe _

theorem polar_surjective (z : Disk) : ∃ (r : Set.Icc (0:ℝ) 1) (a : Circle), polar r a = z := by
  refine ⟨⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.property⟩,Circle.exp z.val.arg,?_⟩
  exact Subtype.ext (Complex.norm_mul_exp_arg_mul_I _)

/-- Interior points retain both coordinates. On the boundary the only
remaining parameter is the direction to the nth power divided by the phase. -/
def coordinates (n : ℕ) (p : Solid) : ℝ × ℂ × ℂ × ℂ :=
  let z := p.1.val
  let t := (p.2 : ℂ)
  (‖z‖,(1 - ‖z‖ : ℂ) * z,(1 - ‖z‖ : ℂ) * t,z^n / t)

abbrev Space (n : ℕ) := range (coordinates n)

def project (n : ℕ) (p : Solid) : Space n := ⟨coordinates n p,p,rfl⟩

theorem continuous_project (n : ℕ) : Continuous (project n) := by
  unfold project coordinates
  apply Continuous.subtype_mk
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_))
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => Circle.coe_ne_zero x.2)

theorem quotient (n : ℕ) : IsQuotientMap (project n) :=
  (continuous_project n).isClosedMap.isQuotientMap (continuous_project n)
    (fun ⟨_,p,h⟩ => ⟨p,Subtype.ext h⟩)

theorem fibers (n : ℕ) (p q : Solid) : project n p = project n q ↔
    p = q ∨ ‖p.1.val‖ = 1 ∧ ‖q.1.val‖ = 1 ∧
      p.1.val ^ n / (p.2 : ℂ) = q.1.val ^ n / (q.2 : ℂ) := by
  rw [Subtype.ext_iff]
  change coordinates n p = coordinates n q ↔ _
  simp only [coordinates,Prod.mk.injEq]
  constructor
  · rintro ⟨e,f,g,h⟩
    by_cases a : ‖p.1.val‖ = 1
    · exact .inr ⟨a,e.symm.trans a,h⟩
    have z : (1 - ‖p.1.val‖ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm a)
    rw [← e] at f g
    exact .inl (Prod.ext (Subtype.ext (mul_left_cancel₀ z f)) (Circle.ext (mul_left_cancel₀ z g)))
  · rintro (rfl|⟨a,b,h⟩)
    · exact ⟨rfl,rfl,rfl,rfl⟩
    simp [a,b,h]

theorem rim_eq (n : ℕ) (a b t s : Circle) :
    project n (rim a,t) = project n (rim b,s) ↔ a^n / t = b^n / s := by
  rw [fibers,← Circle.coe_inj]
  simp only [radius_rim,true_and,Circle.coe_div,Circle.coe_pow]
  exact or_iff_right_of_imp (fun e => by
    rw [show a = b from Circle.ext (congrArg (fun p : Solid => p.1.val) e),
      show t = s from congrArg Prod.snd e])

end CatLib.LensSpace.Geometry
