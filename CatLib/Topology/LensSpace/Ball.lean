/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:35:55 +08:00
-/
module

public import CatLib.Topology.LensSpace.Surgery
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # The complementary ball of the disk skeleton -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


open Real

/-- The meridional disk in the cylinder model. -/
def face (n : ℕ) (z : Disk) : Space n := project n (z,1)
def spine (n : ℕ) := range (face n)
def core (n : ℕ) (t : Circle) : Space n := project n (rim 1,t⁻¹)

theorem face_rim (n : ℕ) (a : Circle) : face n (rim a) = core n (a^n) := by
  unfold face core
  rw [rim_eq]
  simp

theorem core_inj (n : ℕ) : Function.Injective (core n) := by
  intro a b h
  simpa [core,rim_eq] using h

theorem core_in_spine (n : ℕ) [NeZero n] (s : Circle) : core n s ∈ spine n := by
  let a := Circle.exp (Complex.arg s / n)
  have h : a^n = s := by
    unfold a
    rw [← Circle.exp_natCast_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),Circle.exp_arg]
  exact ⟨rim a,(face_rim n a).trans (congrArg _ h)⟩

theorem off_spine (n : ℕ) [NeZero n] (p : Solid) :
    project n p ∉ spine n ↔ ‖p.1.val‖ < 1 ∧ p.2 ≠ 1 := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property) (fun e => h ?_),fun e =>
      h ⟨p.1,by rw [face,← e]⟩⟩
    let a : Circle := ⟨p.1.val,mem_sphere_zero_iff_norm.mpr e⟩
    have q : project n p = core n (a^n/p.2) := by
      change project n (rim a,p.2) = project n (rim 1,_)
      rw [rim_eq]
      simp
    rw [q]
    exact core_in_spine n _
  rintro ⟨hz,ht⟩ ⟨z,e⟩
  rcases (fibers n _ _).mp e with a|a
  · exact ht (congrArg Prod.snd a.symm)
  exact hz.ne a.2.1

abbrev Height := Icc (-1:ℝ) 1
abbrev Cylinder := Disk × Height
def turn (t : Height) := Circle.exp (t.val * π) / Circle.exp π

theorem turn_surj (z : Circle) : ∃ t, turn t = z := by
  let a := z * Circle.exp π
  have l := Complex.neg_pi_lt_arg (a:ℂ)
  have u := Complex.arg_le_pi (a:ℂ)
  refine ⟨⟨Complex.arg a / π,(le_div_iff₀ pi_pos).mpr (by linarith),
    (div_le_iff₀ pi_pos).mpr (by linarith)⟩,?_⟩
  simp only [turn,div_mul_cancel₀ _ pi_pos.ne',Circle.exp_arg]
  exact mul_div_cancel_right z _

theorem turn_cut (t : Height) : turn t ≠ 1 ↔ |t.val| < 1 := by
  rw [turn,Ne,div_eq_one,abs_lt]
  have x : Circle.exp (-π) = Circle.exp π := by
    rw [show -π = π - 2 * π by ring,Circle.exp_sub_two_pi]
  have y := t.property
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne y.1 (fun e => h (by rw [← e,neg_one_mul,x])),
      lt_of_le_of_ne y.2 (fun e => h (by rw [e,one_mul]))⟩
  rintro ⟨l,u⟩ e
  have w := congrArg (fun a : Circle => Complex.arg a) e
  rw [Circle.arg_exp (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
    Circle.arg_exp (by linarith [pi_pos]) le_rfl] at w
  nlinarith [pi_pos]

def cylinder (n : ℕ) (p : Cylinder) := project n (p.1,turn p.2)

theorem cylinder_quotient (n : ℕ) : IsQuotientMap (cylinder n) := by
  have h : Continuous (cylinder n) := (continuous_project n).comp
    (show Continuous (fun p : Cylinder => (p.1,turn p.2)) by unfold turn; fun_prop)
  refine h.isClosedMap.isQuotientMap h ?_
  intro x
  obtain ⟨⟨z,t⟩,rfl⟩ := (quotient n).surjective x
  obtain ⟨r,e⟩ := turn_surj t
  exact ⟨(z,r),by simp [cylinder,e]⟩

theorem away (n : ℕ) [NeZero n] (p : Cylinder) :
    cylinder n p ∉ spine n ↔ ‖p.1.val‖ < 1 ∧ |p.2.val| < 1 := by
  rw [cylinder,off_spine,turn_cut]

theorem unique_off (n : ℕ) [NeZero n] (p q : Cylinder)
    (hp : cylinder n p ∉ spine n) (hq : cylinder n q ∉ spine n)
    (e : cylinder n p = cylinder n q) : p = q := by
  rw [away] at hp hq
  have v := ((fibers n _ _).mp e).resolve_right (fun a => hp.1.ne a.1)
  apply Prod.ext
  · exact (Prod.mk.inj v).1
  have w : turn p.2 = turn q.2 := (Prod.mk.inj v).2
  rw [turn,turn,div_left_inj] at w
  have l (t : Height) (ht : |t.val| < 1) :
      Complex.arg (Circle.exp (t.val*π)) = t.val*π :=
    Circle.arg_exp (by nlinarith [(abs_lt.mp ht).1,pi_pos]) (by nlinarith [(abs_lt.mp ht).2,pi_pos])
  exact Subtype.ext (mul_right_cancel₀ pi_pos.ne' ((l _ hp.2).symm.trans (by rw [w,l _ hq.2])))

abbrev OpenCylinder (n : ℕ) := cylinder n ⁻¹' (spine n)ᶜ

theorem spine_closed (n : ℕ) : IsClosed (spine n) :=
  (isCompact_range (show Continuous (face n) from
    (continuous_project n).comp (continuous_id.prodMk continuous_const))).isClosed

def interior (n : ℕ) [NeZero n] : OpenCylinder n ≃ₜ ↥((spine n)ᶜ) := by
  let f := (spine n)ᶜ.restrictPreimage (cylinder n)
  have q := (cylinder_quotient n).restrictPreimage_isOpen (spine_closed n).isOpen_compl
  have b : Function.Bijective f :=
    ⟨fun p r h => Subtype.ext (unique_off n _ _ p.property r.property (congrArg Subtype.val h)),q.surjective⟩
  let e := Equiv.ofBijective f b
  have c : Continuous e.symm := q.continuous_iff.mpr
    (by change Continuous (e.symm ∘ e); simp; exact continuous_id)
  exact ⟨e,q.continuous,c⟩

theorem in_ball (x : ℂ × ℝ) :
    x ∈ ball (0 : ℂ × ℝ) 1 ↔ ‖x.1‖ < 1 ∧ |x.2| < 1 := by
  rw [mem_ball_zero_iff]
  change max ‖x.1‖ ‖x.2‖ < 1 ↔ _
  rw [max_lt_iff,Real.norm_eq_abs]

def cylinder_ball (n : ℕ) [NeZero n] : ball (0 : ℂ × ℝ) 1 ≃ₜ OpenCylinder n where
  toFun x := by
    have h := (in_ball _).mp x.property
    let p : Cylinder := (⟨x.val.1,mem_closedBall_zero_iff.mpr h.1.le⟩,⟨x.val.2,abs_le.mp h.2.le⟩)
    exact ⟨p,(away n p).mpr h⟩
  invFun p := ⟨(p.val.1.val,p.val.2.val),(in_ball _).mpr ((away n _).mp p.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  continuous_invFun := by fun_prop

/-- Cutting along the disk leaves one open three-ball. -/
def openBall (n : ℕ) [NeZero n] : ball (0 : ℂ × ℝ) 1 ≃ₜ ↥((spine n)ᶜ) :=
  (cylinder_ball n).trans (interior n)

end CatLib.LensSpace.Geometry
