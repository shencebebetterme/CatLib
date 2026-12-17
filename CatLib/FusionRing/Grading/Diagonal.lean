/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:02:47 +08:00
-/
module

public import CatLib.FusionRing.Grading.FiberProductUnique

/-! # Testing transversality of a graded fiber product

The inverse diagonal meets the support only at the unit exactly when
the combined degree is injective on the intersection.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {ι κ A B : Type*} [Ring A] [Ring B] {R : BasedRingData ι A} {S : BasedRingData κ B}
namespace Subgrading
variable {G : Type*} [Group G] (d f : Subgrading R G) {u : ι} (hu : R.basis u = 1)
abbrev common := {i // i ∈ d.carrier ∩ f.carrier}
local notation "K" => Subgrading.common d f

include d in
theorem degree_comm (hc : ∀ i j, R.basis i * R.basis j = R.basis j * R.basis i)
    (a b : G) : a*b = b*a := by
  obtain ⟨i,rfl⟩ := d.surj a
  obtain ⟨j,rfl⟩ := d.surj b
  obtain ⟨x,m⟩ := R.exists_product_index d.unital i.val j.val
  let t : d.carrier := ⟨x,d.closed.mul i.property j.property m⟩
  have n : R.Occurs j.val i.val x := by
    unfold PositiveBasis.Occurs PositiveBasis.coeff
    rw [hc]
    exact m
  exact (d.mul (i := i) (j := j) (x := t) m).symm.trans (d.mul n)

/-- The product of the degrees on the intersection of the supports. -/
def combined (i : K) : G :=
  d.degree ⟨i.val,i.property.1⟩ * f.degree ⟨i.val,i.property.2⟩

def commonDual (i : K) : K := ⟨R.dual i.val,d.closed.dual i.property.1,f.closed.dual i.property.2⟩

variable (comm : ∀ a b : G, a*b = b*a)
include comm in
theorem combined_mul {i j x : K} (h : R.Occurs i.val j.val x.val) :
    d.combined f x = d.combined f i * d.combined f j := by
  unfold combined
  rw [d.mul (i := ⟨i.val,i.property.1⟩) (j := ⟨j.val,j.property.1⟩) h,
    f.mul (i := ⟨i.val,i.property.2⟩) (j := ⟨j.val,j.property.2⟩) h]
  rw [mul_assoc,← mul_assoc (d.degree ⟨j.val,_⟩),comm (d.degree ⟨j.val,_⟩)]
  simp only [mul_assoc]

include comm in
theorem combined_dual (i : K) :
    d.combined f (d.commonDual f i) = (d.combined f i)⁻¹ := by
  unfold combined
  dsimp only [commonDual]
  rw [d.dual ⟨i.val,i.property.1⟩,f.dual ⟨i.val,i.property.2⟩,mul_inv_rev,comm]

theorem combined_one_iff (i : K) :
    d.combined f i = 1 ↔ (d.fiberProduct f).rel i.val (R.dual i.val) := by
  have h := d.matched f ⟨i.val,i.property.1⟩ ⟨R.dual i.val,f.closed.dual i.property.2⟩
  rw [f.dual ⟨i.val,i.property.2⟩] at h
  exact mul_eq_one_iff_eq_inv.trans h.symm

include hu comm in
theorem injective_iff :
    Function.Injective (d.combined f) ↔
      ∀ i, (d.fiberProduct f).rel i (R.dual i) → i = u := by
  constructor
  · intro inj i r
    obtain ⟨a,b,_⟩ := show (d.fiberProduct f).rel i (R.dual i) from r
    have y := f.closed.dual b
    rw [R.dual_involutive] at y
    let x : K := ⟨i,a,y⟩
    let e : K := ⟨u,d.mem_unit hu,f.mem_unit hu⟩
    have q : d.combined f e = 1 := by
      change d.degree ⟨u,_⟩ * f.degree ⟨u,_⟩ = 1
      rw [d.unit hu,f.unit hu,one_mul]
    exact congrArg Subtype.val (inj (((d.combined_one_iff f x).mpr r).trans q.symm))
  intro diag i j eq
  let l := d.commonDual f j
  obtain ⟨z,hz⟩ := R.exists_product_index d.unital i.val l.val
  let x : K := ⟨z,d.closed.mul i.property.1 l.property.1 hz,f.closed.mul i.property.2 l.property.2 hz⟩
  have v : d.combined f x = 1 := by
    rw [d.combined_mul f comm (i := i) (j := l) hz,eq,d.combined_dual f comm,mul_inv_cancel]
  have e : z = u := diag _ ((d.combined_one_iff f x).mp v)
  subst z
  have n := (R.occurs_right_dual i.val (R.dual j.val) u).mp hz
  rw [R.dual_involutive] at n
  exact Subtype.ext ((R.occurs_unit_left hu _ _).mp n).symm

include hu comm in
theorem pointed_intersection (inj : Function.Injective (d.combined f))
    (i : K) {z : ι} (h : R.Occurs i.val (R.dual i.val) z) : z = u := by
  let j := d.commonDual f i
  let x : K := ⟨z,d.closed.mul i.property.1 j.property.1 h,f.closed.mul i.property.2 j.property.2 h⟩
  apply (d.injective_iff f hu comm).mp inj
  apply (d.combined_one_iff f x).mp
  rw [d.combined_mul f comm (i := i) (j := j) (x := x) h,d.combined_dual f comm,mul_inv_cancel]

end Subgrading
end CatLib
