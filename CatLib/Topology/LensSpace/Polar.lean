/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:33:48 +08:00
-/
module

public import CatLib.Topology.LensSpace.Quotient

/-! # Polar parametrizations of the two solid tori -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


abbrev Rad := Icc (0:ℝ) 1
abbrev Polar := Rad × Circle × Circle

def forget (p : Polar) : Solid := (polar p.1 p.2.1,p.2.2)

theorem forget_onto : Function.Surjective forget := by
  rintro ⟨z,t⟩
  obtain ⟨r,a,rfl⟩ := polar_surjective z
  exact ⟨(r,a,t),rfl⟩

theorem forget_quotient : IsQuotientMap forget := by
  have h : Continuous forget := by unfold forget polar; fun_prop
  exact h.isClosedMap.isQuotientMap h forget_onto

theorem polar_eq (r s : Rad) (a b : Circle) :
    polar r a = polar s b ↔ r = s ∧ (r.val = 0 ∨ a = b) := by
  constructor
  · intro e
    have t := congrArg (fun z : Disk => ‖z.val‖) e
    simp only [radius] at t
    have h : r = s := Subtype.ext t
    subst s
    refine ⟨rfl,or_iff_not_imp_left.mpr fun n => ?_⟩
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr n) (congrArg Subtype.val e))
  rintro ⟨rfl,z|rfl⟩
  · apply Subtype.ext; simp [polar,z]
  rfl

def inside (r : Rad) : Rad := ⟨r.val/2,by constructor <;> linarith [r.property.1,r.property.2]⟩
def outside (r : Rad) : Rad := ⟨1-r.val/2,by constructor <;> linarith [r.property.1,r.property.2]⟩

/-- The two solid tori in polar coordinates. The second direction is the
core of the filling torus. -/
def first (n : ℕ) (p : Polar) : Space n :=
  project n (polar (inside p.1) p.2.1,p.2.2)
def second (n : ℕ) (p : Polar) : Space n :=
  project n (polar (outside p.1) p.2.1,p.2.1^n / p.2.2)

theorem first_fibers (n : ℕ) (p q : Polar) :
    first n p = first n q ↔ forget p = forget q := by
  simp only [first,forget,fibers,Prod.mk.injEq,radius,polar_eq]
  have e : inside p.1 = inside q.1 ↔ p.1 = q.1 := by
    simp [inside,Subtype.ext_iff]
  rw [e]
  have h : (inside p.1).val ≠ 1 := by dsimp [inside]; linarith [p.1.property.2]
  simp [h,show (inside p.1).val = 0 ↔ p.1.val = 0 by simp [inside]]

theorem second_fibers (n : ℕ) (p q : Polar) :
    second n p = second n q ↔ forget p = forget q := by
  rcases p with ⟨r,a,t⟩
  rcases q with ⟨s,b,u⟩
  by_cases rs : r = s
  case neg =>
    have nr : outside r ≠ outside s := by
      simp [outside,Subtype.ext_iff] at rs ⊢
      exact rs
    have nh : ¬ ((outside r).val = 1 ∧ (outside s).val = 1) :=
      fun h => nr (Subtype.ext (h.1.trans h.2.symm))
    simp only [second,forget,fibers,Prod.mk.injEq,polar_eq,radius,nr,rs,false_and,false_or]
    tauto
  subst s
  by_cases z : r.val = 0
  · have rim' (l : Rad) (w : l.val = 0) (c : Circle) : polar (outside l) c = rim c := by
        apply Subtype.ext
        simp [polar,outside,w,rim]
    simp [second,forget,rim' r z,rim_eq,polar_eq,z]
  have h : (outside r).val ≠ 1 := by dsimp [outside]; exact fun e => z (by linarith)
  have w : (outside r).val ≠ 0 := by dsimp [outside]; linarith [r.property.2]
  simp only [second,forget,fibers,radius,Prod.mk.injEq,polar_eq,h,w,z,
    false_and,or_false,false_or]
  constructor
  · rintro ⟨⟨hr,rfl⟩,ha⟩
    exact ⟨⟨hr,rfl⟩,by simpa using ha⟩
  rintro ⟨⟨hr,rfl⟩,rfl⟩
  exact ⟨⟨hr,rfl⟩,rfl⟩

end CatLib.LensSpace.Geometry
