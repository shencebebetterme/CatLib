/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:39:09 +08:00
-/
module

public import CatLib.Topology.LensSpace.Loop
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The open disk and the attaching map of the skeleton -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


variable (n : ℕ) [NeZero n]

def surface (z : Disk) : spine n := ⟨face n z,z,rfl⟩
def region := {x : spine n | x.val ∉ range (core n)}

omit [NeZero n] in
theorem face_quotient : IsQuotientMap (surface n) := by
  have h : Continuous (surface n) := ((continuous_project n).comp
    (continuous_id.prodMk (continuous_const (y:=(1:Circle))))).subtype_mk _
  refine h.isClosedMap.isQuotientMap h ?_
  rintro ⟨_,z,rfl⟩
  exact ⟨z,rfl⟩

omit [NeZero n] in
theorem region_preimage (z : Disk) : surface n z ∈ region n ↔ ‖z.val‖ < 1 := by
  change face n z ∉ range (core n) ↔ _
  constructor
  · refine fun h => lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property) (fun e => h ?_)
    let a : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr e⟩
    exact ⟨a^n,(face_rim n a).symm⟩
  rintro l ⟨t,q⟩
  obtain ⟨a,rfl,_⟩ := (boundary n _ _).mp q.symm
  exact l.ne (radius_rim a)

omit [NeZero n] in
theorem continuous_core : Continuous (core n) :=
  (continuous_project n).comp (show Continuous (fun t : Circle => (rim 1,t⁻¹)) by fun_prop)

def openDisk : ball (0 : ℂ) 1 ≃ₜ region n := by
  let f := (region n).restrictPreimage (surface n)
  have h : IsOpen (region n) := (isCompact_range (continuous_core n)).isClosed.isOpen_compl.preimage
    (continuous_subtype_val (p:=fun x => x ∈ spine n))
  have q := (face_quotient n).restrictPreimage_isOpen h
  have b : Function.Bijective f := by
    refine ⟨fun p r e => ?_,q.surjective⟩
    have eq : face n p.val = face n r.val := congrArg (fun a : region n => a.val.val) e
    have l := (region_preimage n _).mp p.property
    have w := ((fibers n _ _).mp eq).resolve_right (fun z => l.ne z.1)
    exact Subtype.ext (Prod.mk.inj w).1
  let e := Equiv.ofBijective f b
  have c : Continuous e.symm := q.continuous_iff.mpr
    (by change Continuous (e.symm ∘ e); simp; exact continuous_id)
  let d : ball (0 : ℂ) 1 ≃ₜ ↥(surface n ⁻¹' region n) := {
    toFun x := ⟨⟨x.val,ball_subset_closedBall x.property⟩,
      (region_preimage n _).mpr (mem_ball_zero_iff.mp x.property)⟩
    invFun p := ⟨p.val.val,mem_ball_zero_iff.mpr ((region_preimage n _).mp p.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact d.trans ⟨e,q.continuous,c⟩

/-- The valence is the actual size of the fiber of the attaching
map at a point of the core. -/
def valence (t : ℝ) :=
  Nat.card {z : Disk // face n z = core n (Circle.exp (2 * Real.pi * t))}

theorem valence_eq (t : ℝ) : valence n t = n :=
  (Nat.card_congr (lifts n t).symm).trans (Nat.card_fin _)

end CatLib.LensSpace.Geometry
