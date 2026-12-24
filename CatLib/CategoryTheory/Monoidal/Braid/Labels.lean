/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:55:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.BraidCoherence
public import CatLib.CategoryTheory.Monoidal.StringDiagram.RealizeRoute
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! # Transport of labels by braids

The cartesian action records where the labels go. Unpacking its tuple
recovers the ordered list of letters of a boundary. Rebracketings of
that list give exactly the straight braid.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
  StringDiagram StringDiagram.Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*}

namespace Braid

/-- Forget parentheses in a tuple for the cartesian action. -/
def toList : (n : ℕ) → power I n → List I
  | 0, _ => []
  | n+1, x => toList n x.1 ++ [x.2]

theorem toList_concat (m n : ℕ) (x : power I m) (y : power I n) :
    toList (m+n) ((concat I m n).hom (x, y)) = toList m x ++ toList n y := by
  induction n with
  | zero => exact (List.append_nil _).symm
  | succ n ih =>
    change (toList (m+n) ((concat I m n).hom (x, y.1)) ++ [y.2]) =
      toList m x ++ (toList n y.1 ++ [y.2])
    rw [ih, List.append_assoc]

end Braid

namespace StringDiagram
namespace Boundary

/-- Read each letter as one strand. -/
abbrev strands (a : Boundary I) := a.obj (fun _ => Braid.strand)

theorem size_strands (a : Boundary I) : a.strands.size = a.width := by
  induction a with
  | empty | wire => rfl
  | pair a b h k => exact congrArg₂ Nat.add h k

/-- The tuple of input labels with all unit positions suppressed. -/
def labels : (a : Boundary I) → (Braid.evaluate I).obj a.strands
  | .empty => PUnit.unit
  | .wire i => (PUnit.unit, i)
  | .pair a b => μ (Braid.evaluate I) a.strands b.strands (labels a, labels b)

theorem read_labels (a : Boundary I) : Braid.toList a.strands.size a.labels = a.word := by
  induction a with
  | empty | wire => rfl
  | pair a b h k =>
    change Braid.toList (a.strands.size+b.strands.size)
      ((Braid.concat I a.strands.size b.strands.size).hom (a.labels, b.labels)) = a.word ++ b.word
    rw [Braid.toList_concat, h, k]

/-- Tuples are compatible with straight braids. -/
theorem word_of_labels {a b : Boundary I} (e : a.strands = b.strands)
    (h : (Braid.evaluate I).map (eqToHom e) a.labels = b.labels) : a.word = b.word := by
  have aux {X Y : Braid} (x : (Braid.evaluate I).obj X) (y : (Braid.evaluate I).obj Y)
      (e : X = Y) (h : (Braid.evaluate I).map (eqToHom e) x = y) :
      Braid.toList X.size x = Braid.toList Y.size y := by
    cases e
    simp only [eqToHom_refl, (Braid.evaluate I).map_id, types_id_apply] at h
    rw [h]
  rw [← read_labels, ← read_labels, aux _ _ e h]

end Boundary
variable {a b : Boundary I}

namespace Move
open Braid

/-- In the braid category every pure rebracketing has no crossings. -/
theorem straight (p : Move I a b) (e : a.strands = b.strands) :
    (p.symmetric.iso (fun _ => strand)).hom = eqToHom e := by
  apply ext_placed
  intro N i hi
  rw [placed_eqToHom]
  clear e
  induction p generalizing i with
  | refl => exact placed_id _ _ _
  | assoc => exact placed_assoc _ _ _ _ _
  | left => exact placed_left _ _ _
  | right =>
    rw [symmetric, StructuralPath.iso_right]
    exact placed_right _ _ _
  | trans p q h k =>
    have d := eq_of_hom (p.symmetric.iso (fun _ => strand)).hom
    rw [symmetric, StructuralPath.iso, Iso.trans_hom, placed_comp, h _ hi,
      k _ (d ▸ hi), mul_one]
  | symm p h =>
    let v := p.symmetric.iso (fun _ => strand)
    have e := congrArg (placed N i) v.hom_inv_id
    have hv : placed N i v.hom = 1 := h _ ((eq_of_hom v.inv) ▸ hi)
    rw [placed_comp, hv, placed_id, mul_one] at e
    exact e
  | pair p q h k =>
    rw [symmetric, StructuralPath.iso, tensorIso_hom]
    change i + (_ ⊗ _ : Braid).size ≤ N at hi
    rw [size_tensor] at hi
    rw [placed_tensor N i _ _ hi, h _ (by omega), k _ (by omega), mul_one]

end Move
end StringDiagram
end CatLib
