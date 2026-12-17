/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:12:23 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Pairing
public import CatLib.RepresentationTheory.PartitionDiagram.LongCycle

/-! # Nondegeneracy on retracts of rows

Every map to or from a finite sum is detected by a component. On a
summand of a single row, move the projector around the trace to see
that a nonzero map can be paired with a map in the opposite direction.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k} {V W : DeligneRep t} {X Y : Row t}

theorem rows_detect_target (f : V ⟶ W) (h : ∀ Y : Row t, ∀ p : W ⟶ (rows t).obj Y, f ≫ p = 0) :
    f = 0 := by
  let A := fun i => (rows t).obj (W.X.X i)
  let e := Mat_.additiveObjIsoBiproduct (toKaroubi (Mat_ (Row t))) W.X
  apply (cancel_mono W.retract.i).mp
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  simpa only [Category.assoc, zero_comp] using!
    h (W.X.X i) (W.retract.i ≫ e.hom ≫ biproduct.π A i)

theorem rows_detect_source (f : V ⟶ W) (h : ∀ X : Row t, ∀ i : (rows t).obj X ⟶ V, i ≫ f = 0) :
    f = 0 := by
  let A := fun i => (rows t).obj (V.X.X i)
  let e := Mat_.additiveObjIsoBiproduct (toKaroubi (Mat_ (Row t))) V.X
  apply (cancel_epi V.retract.r).mp
  apply (cancel_epi e.inv).mp
  apply biproduct.hom_ext'
  intro i
  simpa only [Category.assoc, comp_zero] using!
    h (V.X.X i) (biproduct.ι A i ≫ e.inv ≫ V.retract.r)

def rowTrace (X : Row t) : ((rows t).obj X ⟶ (rows t).obj X) →ₗ[k] k :=
  close t ∘ₗ (rowEquiv X X).symm.toLinearMap

theorem trace_map (f : X ⟶ X) : rowTrace X ((rows t).map f) = close t f :=
  congrArg (close t) ((rowEquiv X X).symm_apply_apply f)

variable [CharZero k]

theorem rowTrace_cyclic (f : (rows t).obj X ⟶ (rows t).obj Y)
    (g : (rows t).obj Y ⟶ (rows t).obj X) : rowTrace X (f ≫ g) = rowTrace Y (g ≫ f) := by
  obtain ⟨a,rfl⟩ := (rows t).map_surjective f
  obtain ⟨b,rfl⟩ := (rows t).map_surjective g
  rw [← Functor.map_comp, ← Functor.map_comp, trace_map, trace_map]
  exact close_cyclic t a b

theorem rowTrace_detects (ht : ∀ n : ℕ, t ≠ (n:k)) (f : (rows t).obj X ⟶ (rows t).obj Y)
    (h : ∀ g, rowTrace X (f ≫ g) = 0) : f = 0 := by
  obtain ⟨a,rfl⟩ := (rows t).map_surjective f
  rw [← (rows t).map_zero]
  congr 1
  apply close_nondegenerate t ht
  intro b
  have q := h ((rows t).map (X := Y) (Y := X) b)
  rw [← Functor.map_comp, trace_map] at q
  exact q

theorem pair_from_retract (ht : ∀ n : ℕ, t ≠ (n:k)) (r : Retract V ((rows t).obj X))
    (f : V ⟶ W) (ne : f ≠ 0) : ∃ g : W ⟶ V, f ≫ g ≠ 0 := by
  by_contra! bad
  apply ne
  apply rows_detect_target
  intro Y p
  apply (cancel_epi r.r).mp
  rw [comp_zero]
  apply rowTrace_detects ht
  intro g
  have z : ((r.r ≫ f ≫ p) ≫ g) ≫ r.r ≫ r.i = 0 := by
    simpa only [Category.assoc, zero_comp, comp_zero] using
      congrArg (fun w => r.r ≫ w ≫ r.i) (bad (p ≫ g ≫ r.r))
  have e := congrArg (rowTrace X) z
  rw [rowTrace_cyclic, map_zero] at e
  simpa only [Category.assoc, r.retract_assoc] using e

theorem pair_to_retract (ht : ∀ n : ℕ, t ≠ (n:k)) (r : Retract V ((rows t).obj X))
    (f : W ⟶ V) (ne : f ≠ 0) : ∃ g : V ⟶ W, g ≫ f ≠ 0 := by
  by_contra! bad
  apply ne
  apply rows_detect_source
  intro Y i
  apply (cancel_mono r.i).mp
  rw [zero_comp]
  apply rowTrace_detects ht
  intro g
  rw [rowTrace_cyclic]
  have z : (r.r ≫ r.i) ≫ g ≫ (i ≫ f) ≫ r.i = 0 := by
    simpa only [Category.assoc, zero_comp, comp_zero] using
      congrArg (fun w => r.r ≫ w ≫ r.i) (bad (r.i ≫ g ≫ i))
  have e := congrArg (rowTrace X) z
  rw [rowTrace_cyclic, map_zero] at e
  simpa only [Category.assoc, r.retract_assoc] using e

end CatLib.PartitionDiagram
