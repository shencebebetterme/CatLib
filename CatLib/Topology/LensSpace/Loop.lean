/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:38:08 +08:00
-/
module

public import CatLib.Topology.LensSpace.Ball
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The cyclic order of the sheets at the core loop -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


open Real
variable (n : ℕ) [NeZero n]

def root := Circle.exp (2 * π / n)

theorem primitive : IsPrimitiveRoot (root n : ℂ) n := by
  have e : (root n : ℂ) = Complex.exp (2 * π * Complex.I / n) := by
    rw [root,Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [e]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)

theorem root_pow : root n ^ n = 1 := by
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_one]
  exact (primitive n).pow_eq_one

/-- The individual lifts of one circuit of the core. -/
def arc (t : ℝ) (i : Fin n) := root n ^ i.val * Circle.exp (2 * π * t / n)

omit [NeZero n] in
theorem arc_continuous (i : Fin n) : Continuous (fun t => arc n t i) := by unfold arc; fun_prop

theorem arc_power (t : ℝ) (i : Fin n) : arc n t i ^ n = Circle.exp (2 * π * t) := by
  rw [arc,mul_pow,← pow_mul,mul_comm i.val,pow_mul,root_pow,one_pow,one_mul,
    ← Circle.exp_natCast_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem arc_injective (t : ℝ) : Function.Injective (arc n t) := by
  intro i j e
  unfold arc at e
  have w := congrArg (fun a : Circle => (a:ℂ)) (mul_right_cancel e)
  simp only [Circle.coe_pow] at w
  exact Fin.ext ((primitive n).pow_inj i.isLt j.isLt w)

theorem arc_range (t : ℝ) (a : Circle) :
    a ∈ range (arc n t) ↔ a^n = Circle.exp (2 * π * t) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact arc_power n t i
  intro e
  let b := Circle.exp (2 * π * t / n)
  have h : (a/b)^n = 1 := by
    unfold b
    rw [div_pow,← Circle.exp_natCast_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),e]
    simp
  have w : ((a/b:Circle) : ℂ)^n = 1 := by rw [← Circle.coe_pow,h,Circle.coe_one]
  obtain ⟨i,hi,eq⟩ := (primitive n).eq_pow_of_pow_eq_one w
  have v : root n ^ i = a / b := Circle.ext ((Circle.coe_pow _ _).trans eq)
  exact ⟨⟨i,hi⟩,show root n ^ i * b = a by rw [v]; simp⟩

theorem arc_cycle (i : Fin n) : arc n 1 i = arc n 0 (finRotate n i) := by
  simp only [arc,mul_one,mul_zero,zero_div,Circle.exp_zero]
  change root n ^ i.val * root n = _
  rw [← pow_succ]
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rcases i with ⟨i,hi⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl|h
    · rw [finRotate_last']
      exact (root_pow _).trans (pow_zero _).symm
    rw [finRotate_of_lt h]

omit [NeZero n] in
theorem boundary (z : Disk) (s : Circle) :
    face n z = core n s ↔ ∃ a, z = rim a ∧ a^n = s := by
  constructor
  · intro e
    have v : ‖z.val‖ = 1 := by
      rcases (fibers n _ _).mp e with a|a
      · exact (congrArg (fun p : Solid => ‖p.1.val‖) a).trans (radius_rim _)
      exact a.1
    let a : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr v⟩
    refine ⟨a,rfl,core_inj n ?_⟩
    rw [← face_rim]
    exact e
  rintro ⟨a,rfl,rfl⟩
  exact face_rim n a

def lifts (t : ℝ) :
    Fin n ≃ {z : Disk // face n z = core n (Circle.exp (2*π*t))} := by
  let f : Fin n → {z : Disk // face n z = core n (Circle.exp (2*π*t))} :=
    fun i => ⟨rim (arc n t i),(boundary n _ _).mpr ⟨_,rfl,arc_power n t i⟩⟩
  refine Equiv.ofBijective f ⟨fun i j h => arc_injective n t (Circle.ext ?_),?_⟩
  · exact congrArg (fun x => x.val.val) h
  rintro ⟨z,hz⟩
  obtain ⟨a,ha,w⟩ := (boundary n _ _).mp hz
  obtain ⟨i,rfl⟩ := (arc_range n t _).mpr w
  exact ⟨i,Subtype.ext ha.symm⟩

end CatLib.LensSpace.Geometry
