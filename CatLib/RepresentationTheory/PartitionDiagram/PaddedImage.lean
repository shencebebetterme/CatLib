/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:50:19 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.FirstOccurrence
public import CatLib.RepresentationTheory.SpechtPadded

/-! # The integer specialization of every labeled indecomposable -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Specht
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (n : ℕ) {r : ℕ}
local notation "I" => interpolate k n

/-- Removing the first row gives the label of the unique preimage
of a Specht module among surviving indecomposables. -/
theorem interpolate_tail (p : Nat.Partition n) :
    Nonempty ((I).obj (labeled (n:k) (tail p)) ≅ representation k p) := by
  let : NeZero (Nat.card (Equiv.Perm (Fin n)) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨V,i,⟨e⟩⟩ := exists_survivor k n (representation k p)
  obtain ⟨a⟩ := iso_of_shape (labeled_indecomposable (n:k) (tail p)) i
    (labeled_shape _ _) (shape_of_image k p i e)
  exact ⟨(I).mapIso a ≪≫ e⟩

/-- EGNO 9.12.5(iii). When the new first row fits, the image is the
irreducible representation obtained by padding the partition. -/
theorem interpolate_pad (q : Nat.Partition r) (h : r + firstRow q ≤ n) :
    Nonempty ((I).obj (labeled (n:k) q) ≅ representation k (pad n q h)) := by
  let a : TailLabel n := ⟨r,q,h⟩
  have H (x : TailLabel n) : Nonempty ((I).obj (labeled (n:k) x.2.val) ≅
      representation k ((depthTailEquiv n).symm x)) := by
    obtain ⟨p,rfl⟩ := (depthTailEquiv n).surjective x
    rw [Equiv.symm_apply_apply]
    exact interpolate_tail k n p
  exact H a

/-- EGNO 9.12.5(iii). A partition whose proposed first row is too
short has zero image, including when there are too few boxes. -/
theorem interpolate_zero (q : Nat.Partition r) (h : n < r + firstRow q) :
    IsZero ((I).obj (labeled (n:k) q)) := by
  let : NeZero (Nat.card (Equiv.Perm (Fin n)) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have i := labeled_indecomposable (n:k) q
  rcases interpolate_simple_or_zero k n i with s | z
  · obtain ⟨p,⟨e⟩⟩ := exists_shape k ((I).obj (labeled (n:k) q))
    have e' := shape_of_image k p i e.symm
    have l := labeled_shape (n:k) q
    have b : ∀ a : Shapes, HasShape (labeled (n:k) q) a.2 → n < a.1 + firstRow a.2 := by
      rintro ⟨m,u⟩ hu
      change HasShape _ u at hu
      obtain rfl := hu.size l
      rw [hu.unique l]
      exact h
    exact ((b ⟨_,tail p⟩ e').not_ge (depth_add_firstRow_tail p)).elim
  · exact z

theorem interpolate_zero_iff (q : Nat.Partition r) :
    IsZero ((I).obj (labeled (n:k) q)) ↔ n < r + firstRow q := by
  refine ⟨fun z => ?_, interpolate_zero k n q⟩
  by_contra! h
  obtain ⟨e⟩ := interpolate_pad k n q h
  exact id_nonzero (representation k (pad n q h)) ((z.of_iso e.symm).eq_of_src _ _)

end CatLib.PartitionDiagram
