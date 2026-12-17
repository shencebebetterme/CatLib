/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:49:42 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.MinimalAction
public import CatLib.RepresentationTheory.SpechtOccurrence
public import CatLib.RepresentationTheory.YoungPadding

/-! # Identifying the surviving label at an integer parameter

The first row on which a Specht module occurs has length equal to
the number of boxes below its first row. On that row, the place
projector for the remaining diagram is the unique surviving type.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A nonzero map from a simple object to a finite sum of simples splits. -/
theorem IsFiniteSemisimple.retract_of_simple {C : Type*} [Category* C] [Abelian C]
    {P X : C} (h : IsFiniteSemisimple P) [Simple X] (f : X ⟶ P) (hf : f ≠ 0) :
    Nonempty (Retract X P) := by
  obtain ⟨n,V,s,⟨e⟩⟩ := h
  have nz : ∃ i, (f ≫ e.hom) ≫ biproduct.π V i ≠ 0 := by
    by_contra! g
    have z : f ≫ e.hom = 0 := biproduct.hom_ext _ _ (fun i => by simpa using g i)
    exact hf ((cancel_mono e.hom).mp (z.trans (zero_comp).symm))
  obtain ⟨i,hi⟩ := nz
  let g := (f ≫ e.hom) ≫ biproduct.π V i
  let := s i
  have : IsIso g := isIso_of_hom_simple hi
  refine ⟨⟨f, e.hom ≫ biproduct.π V i ≫ inv g, ?_⟩⟩
  rw [← Category.assoc, ← Category.assoc]
  exact IsIso.hom_inv_id g

namespace PartitionDiagram
open Specht

variable (k : Type) [Field k] [CharZero k] {n r : ℕ} (p : Nat.Partition n)
local notation "I" => interpolate k n
local notation "R" => rows (n:k)
local notation "W" => representation k p
local notation "D" => standard (n:k) (depth p)

/-- No shorter row contains this Specht module. -/
theorem vanish_below_depth (Y : Row (n:k)) (lt : Fintype.card Y < depth p)
    (a : (W) ⟶ (I).obj ((R).obj Y)) : a = 0 := by
  let e := relabelIso (X := Y) (Y := standard (n:k) (Fintype.card Y)) (Fintype.equivFin Y)
  let j := (I).mapIso ((R).mapIso e) ≪≫ interpolateRow k n _
  apply (cancel_mono j.hom).mp
  rw [zero_comp]
  exact colors_vanish k p lt (a ≫ j.hom)

variable {V : DeligneRep (n:k)}

/-- Lift a splitting through the full functor. An endomorphism inducing
the identity on a nonzero image of an indecomposable is a unit. -/
theorem retract_at_depth (i : Indecomposable V) (e : (I).obj V ≅ (W)) :
    Nonempty (Retract V ((R).obj (D))) := by
  let : NeZero (Nat.card (Equiv.Perm (Fin n)) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨f,hf⟩ := colors_occurs k p
  obtain ⟨s⟩ := (FiniteGroupRepresentations.semisimple k _ _).retract_of_simple f hf
  let j := interpolateRow k n (D)
  obtain ⟨b,hb⟩ := (I).map_surjective (e.hom ≫ s.i ≫ j.inv)
  obtain ⟨c,hc⟩ := (I).map_surjective (j.hom ≫ s.r ≫ e.inv)
  have nz : ¬ IsZero ((I).obj V) := by
    intro z
    exact id_nonzero (W) ((z.of_iso e.symm).eq_of_src _ _)
  have := isIso_of_image_identity k (I) i nz (b ≫ c) (by
    rw [Functor.map_comp,hb,hc,Category.assoc,Category.assoc,j.inv_hom_id_assoc,
      s.retract_assoc,e.hom_inv_id])
  exact ⟨⟨b,c ≫ inv (b ≫ c), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩

theorem size_of_image {q : Nat.Partition r} (i : Indecomposable V)
    (h : HasShape V q) (e : (I).obj V ≅ (W)) : r = depth p := by
  obtain ⟨s,hs⟩ := h
  have m := minimal_of_symbol_ne_zero s (by rw [hs]; exact projector_ne_zero k q)
  obtain ⟨a⟩ := retract_at_depth k p i e
  apply le_antisymm
  · exact le_of_not_gt fun lt => (m (D) (by simpa using lt)).false a
  · by_contra! lt
    have z := vanish_below_depth k p _ (by rw [card_standard]; exact lt)
      (e.inv ≫ (I).map s.i)
    apply id_nonzero (W)
    have eq := congrArg (fun u => u ≫ (I).map s.r ≫ e.hom) z
    simp only [Category.assoc, zero_comp] at eq
    rw [← Category.assoc _ _ e.hom, ← Functor.map_comp, s.retract,
      CategoryTheory.Functor.map_id, Category.id_comp, e.inv_hom_id] at eq
    exact eq

theorem shape_of_image [IsAlgClosed k] (i : Indecomposable V) (e : (I).obj V ≅ (W)) :
    HasShape V (tail p) := by
  obtain ⟨r,q,h⟩ := shape_of_indecomposable i
  obtain rfl := (size_of_image k p i h e).symm
  obtain ⟨s,hs⟩ := h
  let a := e.inv ≫ (I).map s.i
  let j := interpolateRow k n (D)
  have fid : a ≫ (I).map s.r ≫ e.hom = 𝟙 (W) := by
    unfold a
    rw [Category.assoc, ← Category.assoc _ _ e.hom, ← Functor.map_comp,
      s.retract, CategoryTheory.Functor.map_id, Category.id_comp, e.inv_hom_id]
  have ne : a ≫ j.hom ≠ 0 := by
    intro z
    have z' := (cancel_mono j.hom).mp (z.trans (zero_comp).symm)
    exact id_nonzero (W) (by rw [← fid,z',zero_comp])
  have fixed : a ≫ (I).map (permMap (D) (projector k q)) = a := by
    rw [← hs, ← symbol_on_first_row k n (fun Y lt =>
      vanish_below_depth k p Y (by rwa [card_standard] at lt))]
    unfold a
    rw [Category.assoc, ← Functor.map_comp, s.retract_assoc]
  have eq : q = tail p := by
    apply tail_of_fixed k p q (a ≫ j.hom) ne
    intro x
    have v := interpolate_places k n (depth p) (projector k q) (a.hom.hom x)
    have b := congrArg (fun f => (f ≫ j.hom).hom.hom.hom x) fixed
    exact v.symm.trans b
  exact eq ▸ (show HasShape V q from ⟨s,hs⟩)

end PartitionDiagram
end CatLib
