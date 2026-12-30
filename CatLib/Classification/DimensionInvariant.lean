/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:19:00 +08:00
-/
module

public import CatLib.Classification.Invariant
public import CatLib.FusionCategory.Grothendieck.DimensionClasses

/-! # Fibers of a complete dimension invariant -/

@[expose] public section
noncomputable section
namespace CatLib.ClassifiedBy
open CategoryTheory FusionTable TensorCategory

universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}
    {allowed : k → Prop}
    (c : ClassifiedBy (Realization.tensorSetoid.{u,v} k h)
      (fun P => globalDim k P.C) allowed)

theorem dimension_label (q : Quotient (Realization.tensorSetoid.{u,v} k h)) :
    (c.classesEquiv q).val = Realization.classDimension q := by
  obtain ⟨P⟩ := q
  rfl

include c

theorem unique_dimension_iff (z : k) :
    allowed z ↔ ∃! q : Quotient (Realization.tensorSetoid.{u,v} k h),
      Realization.classDimension q = z := by
  simpa only [c.dimension_label] using c.existsUnique_class_iff z

theorem dimension_fiber_one {z : k} (hz : allowed z) :
    Nat.card (Realization.DimensionFiber.{u,v} h z) = 1 := by
  obtain ⟨x,hx,u⟩ := (c.unique_dimension_iff z).mp hz
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨x,hx⟩⟩⟩
  exact fun p q => Subtype.ext ((u _ p.property).trans (u _ q.property).symm)

end CatLib.ClassifiedBy
