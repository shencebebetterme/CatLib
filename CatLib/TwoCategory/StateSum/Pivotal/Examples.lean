/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:11:54 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Amplitude
public import CatLib.TwoCategory.StateSum.Pivotal.Caps
public import CatLib.TwoCategory.StateSum.Pivotal.Delooping

/-! # Comparing all cuts of a pointed diagram

On the scalar skeleton, evaluation at the target cap gives the same
scalar as evaluation at the source cup in either coorientation. The
two pastings in five-object coherence can then be compared by their
closed evaluations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Skeleton
open CategoryTheory Pointed.Pentagon
open scoped Pseudofunctor.StrongTrans
variable {G A : Type*} [Group G] [CommGroup A] {x y : Vertex G A}

@[simp] theorem frontCap {f : x ⟶ y} (u : f ⟶ f) :
    ((surface G A).frontCap u : A) = u := by
  change (1 : A) * (1 * (u : A) * 1) = _
  simp

@[simp] theorem backCap {f : x ⟶ y} (u : f ⟶ f) :
    ((surface G A).backCap u : A) = u := by
  change (1 : A) * ((u : A) * 1 * 1) = _
  simp

/-- The source and target cuts and both coorientations agree. -/
theorem fourClosures (G A : Type*) [Group G] [CommGroup A] :
    (surface G A).FourClosures :=
  fun u => ⟨(front u).trans (back u).symm, (front u).trans (frontCap u).symm,
    (front u).trans (backCap u).symm⟩

theorem eq_iff_closed {f : x ⟶ y} (u v : f ⟶ f) :
    u = v ↔ (surface G A).front u = (surface G A).backCap v := by
  rw [front, backCap]

/-- Equality of the closed six-face pastings detects the five-object
coherence equation of the original modification. -/
theorem coherent_iff_closed (P : short G A ≅ long G A) :
    Coherent P ↔ ∀ a b c d e,
      (surface G A).front (positive P a b c d e) =
        (surface G A).backCap (negative P a b c d e) := by
  exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun d => forall_congr' fun e =>
      eq_iff_closed (positive P a b c d e) (negative P a b c d e)

/-- The four-cocycle equation is exactly the closed diagram equation. -/
theorem closed_iff_cocycle (π : G → G → G → G → A) :
    (∀ a b c d e, (surface G A).front (positive (pentagonator π) a b c d e) =
      (surface G A).backCap (negative (pentagonator π) a b c d e)) ↔ IsFourCocycle π :=
  (coherent_iff_closed (pentagonator π)).symm.trans (coherent_iff (pentagonator π))

end CatLib.TwoCategory.StateSum.Skeleton
