/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:53:30 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.PaddedImage
public import CatLib.RepresentationTheory.PartitionDiagram.Semisimple

/-! # The range of semisimplicity needed for a row of bounded length

On rows of length at most d, specialization is fully faithful when
there are at least 2d colors. This gives Schur's lemma on summands of
these rows without requiring the whole envelope to be abelian.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type} [Field k] {t : k} {d : ℕ}

def Stable (t : k) (d : ℕ) : Prop := ∀ n : ℕ, t = (n:k) → 2 * d ≤ n

theorem Stable.mono {e : ℕ} (h : Stable t d) (le : e ≤ d) : Stable t e :=
  fun n eq => (Nat.mul_le_mul_left 2 le).trans (h n eq)

/-- Summands of single rows of length at most d. -/
def InRows (d : ℕ) (V : DeligneRep t) : Prop :=
  ∃ X : Row t, Fintype.card X ≤ d ∧ Nonempty (Retract V ((rows t).obj X))

theorem InRows.of_retract {V W : DeligneRep t} (v : InRows d V) (s : Retract W V) :
    InRows d W := by
  obtain ⟨X,h,⟨r⟩⟩ := v
  exact ⟨X,h,⟨s.trans r⟩⟩

theorem InRows.mono {V : DeligneRep t} {e : ℕ} (v : InRows d V) (h : d ≤ e) :
    InRows e V := by
  obtain ⟨X,l,r⟩ := v
  exact ⟨X,l.trans h,r⟩

section Integer
variable (k : Type) [Field k] (n : ℕ) {V W : DeligneRep (n:k)}
local notation "I" => interpolate k n
local notation "R" => rows (n:k)

theorem interpolate_injective_rows {X Y : Row (n:k)}
    (le : Fintype.card X + Fintype.card Y ≤ n) :
    Function.Injective ((I).map (X := (R).obj X) (Y := (R).obj Y)) := by
  intro f g eq
  obtain ⟨a,rfl⟩ := (R).map_surjective f
  obtain ⟨b,rfl⟩ := (R).map_surjective g
  have same : (specialize k n).map a = (specialize k n).map b := by
    apply (cancel_epi (interpolateRow k n X).hom).mp
    rw [← interpolateRow_natural, ← interpolateRow_natural, eq]
  apply congrArg (R).map
  apply evaluate_injective k n (A := X) (B := Y) (by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum]
    exact le)
  apply Matrix.toLinearMapRight'.injective
  exact congrArg (fun f => f.hom.hom.hom) same

theorem interpolate_injective_on (large : 2 * d ≤ n) (v : InRows d V) (w : InRows d W) :
    Function.Injective ((I).map (X := V) (Y := W)) := by
  obtain ⟨X,hx,⟨r⟩⟩ := v
  obtain ⟨Y,hy,⟨s⟩⟩ := w
  intro f g h
  have eq : r.r ≫ f ≫ s.i = r.r ≫ g ≫ s.i :=
    interpolate_injective_rows k n (by omega) (by simp only [Functor.map_comp,h])
  have e := congrArg (fun a => r.i ≫ a ≫ s.r) eq
  simpa only [Category.assoc, r.retract_assoc, s.retract, Category.comp_id] using e

theorem interpolate_simple_on [CharZero k] (large : 2 * d ≤ n) (v : InRows d V)
    (i : Indecomposable V) : Simple ((I).obj V) := by
  let : NeZero (Nat.card (Equiv.Perm (Fin n)) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  refine (interpolate_simple_or_zero k n i).resolve_right fun z => i.1 ?_
  rw [IsZero.iff_id_eq_zero]
  apply interpolate_injective_on k n large v v
  exact z.eq_of_src _ _

end Integer

variable [CharZero k] {V W : DeligneRep t}

/-- Schur's lemma in the stable range. -/
theorem Stable.iso (h : Stable t d) (v : InRows d V) (w : InRows d W)
    (i : Indecomposable V) (j : Indecomposable W) (f : V ⟶ W) (ne : f ≠ 0) : IsIso f := by
  by_cases gen : ∀ n : ℕ, t ≠ (n:k)
  · exact iso_of_nonzero gen i j f ne
  push Not at gen
  obtain ⟨n,rfl⟩ := gen
  have large := h n rfl
  let F := interpolate k n
  have : Simple (F.obj V) := interpolate_simple_on k n large v i
  have : Simple (F.obj W) := interpolate_simple_on k n large w j
  have nz : F.map f ≠ 0 := fun z => ne (interpolate_injective_on k n large v w
    (z.trans (F.map_zero _ _).symm))
  have := isIso_of_hom_simple nz
  obtain ⟨g,hg⟩ := F.map_surjective (inv (F.map f))
  refine ⟨g,interpolate_injective_on k n large v v ?_,interpolate_injective_on k n large w w ?_⟩
  · rw [F.map_comp,hg,IsIso.hom_inv_id,F.map_id]
  · rw [F.map_comp,hg,IsIso.inv_hom_id,F.map_id]

variable {r : ℕ} {q : Nat.Partition r}

theorem HasShape.inRows (a : HasShape V q) : InRows r V :=
  ⟨standard t r, (card_standard t r).le, ⟨a.choose⟩⟩

theorem HasShape.le (a : HasShape V q) (v : InRows d V) : r ≤ d := by
  obtain ⟨X,l,⟨s⟩⟩ := v
  obtain ⟨b,hb⟩ := a
  have m := minimal_of_symbol_ne_zero b (by rw [hb]; exact Specht.projector_ne_zero k q)
  exact le_of_not_gt fun gt => (m X (by rw [card_standard]; omega)).false s

theorem labeled_inRows (t : k) (q : Nat.Partition r) : InRows r (labeled t q) :=
  (labeled_shape t q).inRows

end CatLib.PartitionDiagram
