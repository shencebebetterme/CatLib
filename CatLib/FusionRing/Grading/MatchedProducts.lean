/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:03:52 +08:00
-/
module

public import CatLib.FusionRing.Grading.Diagonal

/-! # Products with matching degrees -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {ι κ A B : Type*} [Ring A] [Ring B] {R : BasedRingData ι A} {S : BasedRingData κ B}
namespace Subgrading
variable {G : Type*} [Group G] (d f : Subgrading R G) {u : ι} (hu : R.basis u = 1)
local notation "K" => Subgrading.common d f

/-- The tensor products of the two projected supports cover all labels. -/
def Spans : Prop := ∀ x, ∃ i ∈ d.carrier, ∃ j ∈ f.carrier, R.Occurs i j x

/-- Only pairs with matching degrees are used. -/
def MatchedSpans : Prop := ∀ x, ∃ i j, (d.fiberProduct f).rel i j ∧ R.Occurs i j x

variable (comm : ∀ a b : G, a*b = b*a)

include comm in
theorem surjective_of_matched (cover : d.MatchedSpans f) : Function.Surjective (d.combined f) := by
  intro g
  obtain ⟨x,rfl⟩ := d.surj g
  obtain ⟨i,j,⟨a,b,e⟩,h⟩ := cover x.val
  have c := d.closed.mul (d.closed.dual a) x.property ((R.occurs_left_dual _ _ _).mp h)
  refine ⟨⟨j,c,b⟩,?_⟩
  change d.degree ⟨j,c⟩ * f.degree ⟨j,b⟩ = d.degree x
  rw [d.mul (i := ⟨i,a⟩) (j := ⟨j,c⟩) h,e,comm]

include comm in
/-- Insert t and its dual between the two factors and reassociate. This
adjusts the degrees while preserving the desired constituent. -/
theorem matched_iff :
    d.MatchedSpans f ↔ d.Spans f ∧ Function.Surjective (d.combined f) := by
  constructor
  · intro cover
    refine ⟨?_,d.surjective_of_matched f comm cover⟩
    intro x
    obtain ⟨i,j,⟨a,b,_⟩,h⟩ := cover x
    exact ⟨i,a,j,b,h⟩
  rintro ⟨span,surj⟩ x
  obtain ⟨i,a,j,b,h⟩ := span x
  obtain ⟨t,ht⟩ := surj ((d.degree ⟨i,a⟩)⁻¹ * f.degree ⟨j,b⟩)
  obtain ⟨u,e⟩ := d.unital
  obtain ⟨m,p,q⟩ := (R.occurs_assoc i t.val (R.dual t.val) i).mpr
    ⟨u,(R.coeff_dual_unit e _).trans_ne one_ne_zero,(R.occurs_unit_right e _ _).mpr rfl⟩
  obtain ⟨n,r,s⟩ := (R.occurs_assoc m (R.dual t.val) j x).mp ⟨i,q,h⟩
  refine ⟨m,n,⟨d.closed.mul a t.property.1 p,
    f.closed.mul (f.closed.dual t.property.2) b r,?_⟩,s⟩
  rw [d.mul (i := ⟨i,a⟩) (j := ⟨t.val,t.property.1⟩) p,
    f.mul (i := ⟨R.dual t.val,f.closed.dual t.property.2⟩) (j := ⟨j,b⟩) r,
    f.dual ⟨t.val,t.property.2⟩]
  apply (eq_inv_mul_iff_mul_eq).mpr
  unfold combined at ht
  rw [comm,mul_assoc,ht,mul_inv_cancel_left]

end Subgrading
end CatLib
