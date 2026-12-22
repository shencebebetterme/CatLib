/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:34:37 +08:00
-/
module

public import CatLib.Topology.LensSpace.Polar

/-! # Integral surgery on an unknot -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


/-- Equality of images across the two charts is exactly the surgery slope. -/
theorem seam (n : ℕ) (r s : Rad) (a b t u : Circle) :
    first n (r,a,t) = second n (s,b,u) ↔
      r.val = 1 ∧ s.val = 1 ∧ a = b ∧ t = b^n / u := by
  have h : (inside r).val ≠ 1 := by dsimp [inside]; linarith [r.property.2]
  have e : inside r = outside s ↔ r.val = 1 ∧ s.val = 1 := by
    rw [Subtype.ext_iff]
    change r.val/2 = 1-s.val/2 ↔ _
    constructor
    · intro z
      constructor <;> linarith [r.property.2,s.property.2]
    rintro ⟨x,y⟩
    rw [x,y]
    norm_num
  simp only [first,second,fibers,radius,Prod.mk.injEq,polar_eq,e,h,false_and,or_false]
  have w : r.val = 1 → (inside r).val ≠ 0 := by intro v; simp [inside,v]
  grind

def chart {Y : Type} (f : Polar → Y) (h : ∀ p q, f p = f q ↔ forget p = forget q) :
    Solid ↪ Y where
  toFun p := f (forget_onto p).choose
  inj' := by
    intro p q e
    simpa only [Exists.choose_spec (forget_onto p),Exists.choose_spec (forget_onto q)] using
      (h _ _).mp e

theorem chart_forget {Y : Type} (f : Polar → Y)
    (h : ∀ p q, f p = f q ↔ forget p = forget q) (p : Polar) : chart f h (forget p) = f p :=
  (h _ _).mpr (forget_onto (forget p)).choose_spec

theorem continuous_chart {Y : Type} [TopologicalSpace Y] (f : Polar → Y)
    (h : ∀ p q, f p = f q ↔ forget p = forget q) (c : Continuous f) :
    Continuous (chart f h) := by
  rw [forget_quotient.continuous_iff,show (chart f h) ∘ forget = f from funext (chart_forget f h)]
  exact c

def exterior (n : ℕ) := chart (first n) (first_fibers n)
def filling (n : ℕ) := chart (second n) (second_fibers n)

theorem continuous_exterior (n : ℕ) : Continuous (exterior n) := by
  apply continuous_chart
  unfold first
  apply (continuous_project n).comp
  unfold polar inside
  fun_prop

theorem continuous_filling (n : ℕ) : Continuous (filling n) := by
  apply continuous_chart
  unfold second
  apply (continuous_project n).comp
  unfold polar outside
  fun_prop

theorem glue (n : ℕ) (p q : Solid) :
    exterior n p = filling n q ↔
      ∃ a : Circle, p = (rim a,a^n / q.2) ∧ q.1 = rim a := by
  obtain ⟨⟨r,a,t⟩,rfl⟩ := forget_onto p
  obtain ⟨⟨s,b,u⟩,rfl⟩ := forget_onto q
  rw [exterior,filling,chart_forget,chart_forget,seam]
  let one : Rad := ⟨1,by norm_num⟩
  have rim' (z : Circle) : rim z = polar one z := by
    apply Subtype.ext; simp [polar,one,rim]
  simp only [forget,Prod.mk.injEq,rim',polar_eq]
  have k (l : Rad) : l = one ↔ l.val = 1 := Subtype.ext_iff
  simp only [k]
  constructor
  · rintro ⟨hr,hs,rfl,rfl⟩
    exact ⟨a,⟨⟨hr,.inr rfl⟩,rfl⟩,hs,.inr rfl⟩
  rintro ⟨c,⟨⟨hr,w⟩,ht⟩,hs,z⟩
  have ac := w.resolve_left (by linarith)
  have bc := z.resolve_left (by linarith)
  subst a b
  exact ⟨hr,hs,rfl,ht⟩

theorem cover (n : ℕ) (x : Space n) :
    x ∈ range (exterior n) ∨ x ∈ range (filling n) := by
  obtain ⟨⟨z,t⟩,rfl⟩ := (quotient n).surjective x
  obtain ⟨r,a,rfl⟩ := polar_surjective z
  rcases le_total (2*r.val) 1 with h|h
  · let s : Rad := ⟨2*r.val,by linarith [r.property.1],h⟩
    left
    refine ⟨forget (s,a,t),?_⟩
    rw [exterior,chart_forget]
    have sr : inside s = r := Subtype.ext (by dsimp [inside,s]; ring)
    simp only [first,sr]
  · let s : Rad := ⟨2-2*r.val,by linarith [r.property.2],by linarith⟩
    right
    refine ⟨forget (s,a,a^n/t),?_⟩
    rw [filling,chart_forget]
    have sr : outside s = r := Subtype.ext (by dsimp [outside,s]; ring)
    simp [second,sr]

/-- The ordinary gluing of two solid tori with the meridian of the
filling torus running once along the longitude and n times around the
meridian of the unknot exterior. -/
theorem surgery_quotient (n : ℕ) :
    IsQuotientMap (Sum.elim (exterior n) (filling n)) := by
  have c : Continuous (Sum.elim (exterior n) (filling n)) := by
    rw [continuous_sum_dom]
    exact ⟨continuous_exterior n,continuous_filling n⟩
  refine c.isClosedMap.isQuotientMap c ?_
  intro x
  rcases cover n x with ⟨p,rfl⟩|⟨q,rfl⟩
  · exact ⟨.inl p,rfl⟩
  exact ⟨.inr q,rfl⟩

end CatLib.LensSpace.Geometry
