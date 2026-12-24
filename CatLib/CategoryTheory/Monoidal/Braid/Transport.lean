/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:55:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Labels

/-! # A structural braid carries the labels of its source to its target -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
  StringDiagram StringDiagram.Boundary Braid
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {W X Y Z : Braid}

namespace Braid

theorem map_tuple (f : W ⟶ X) (g : Y ⟶ Z)
    (x : (evaluate I).obj W) (y : (evaluate I).obj Y) :
    (evaluate I).map (f ⊗ₘ g) (μ (evaluate I) W Y (x, y)) =
      μ (evaluate I) X Z ((evaluate I).map f x, (evaluate I).map g y) :=
  types_congr_hom (μ_natural (evaluate I) f g).symm (x, y)

theorem map_swap (x : (evaluate I).obj X) (y : (evaluate I).obj Y) :
    (evaluate I).map (β_ X Y).hom (μ (evaluate I) X Y (x, y)) =
      μ (evaluate I) Y X (y, x) :=
  types_congr_hom (Functor.LaxBraided.braided (F := evaluate I) X Y) (x, y)

theorem map_inv {f : X ⟶ Y} {x : (evaluate I).obj X} {y : (evaluate I).obj Y}
    (h : (evaluate I).map f x = y) : (evaluate I).map (inv f) y = x := by
  rw [← h, ← types_comp_apply, ← (evaluate I).map_comp, IsIso.hom_inv_id,
    (evaluate I).map_id, types_id_apply]

end Braid

namespace StringDiagram.StructuralPath
variable {a b : Boundary I}

/-- The arrow in the strict braid category. Its group element is `p.braid`. -/
abbrev underlying (p : StructuralPath I a b) : a.strands ⟶ b.strands :=
  (p.iso (fun _ => strand)).hom

theorem carries_labels (p : StructuralPath I a b) :
    (evaluate I).map p.underlying a.labels = b.labels := by
  induction p with
  | refl a => exact types_congr_hom ((evaluate I).map_id a.strands) a.labels
  | assoc x y z =>
    exact types_congr_hom
      (associativity (evaluate I) x.strands y.strands z.strands) ((x.labels, y.labels), z.labels)
  | left x =>
    exact types_congr_hom (left_unitality (evaluate I) x.strands).symm (PUnit.unit, x.labels)
  | swap x y => exact map_swap x.labels y.labels
  | symm p ih =>
    have e := Braid.map_inv ih
    rw [show inv p.underlying = p.symm.underlying from
      IsIso.inv_eq_of_inv_hom_id (p.iso _).inv_hom_id] at e
    exact e
  | trans p q ih jh =>
    rw [show (p.trans q).underlying = p.underlying ≫ q.underlying from rfl,
      (evaluate I).map_comp, types_comp_apply, ih, jh]
  | @pair a b x y p q ih jh =>
    exact (map_tuple p.underlying q.underlying a.labels x.labels).trans
      (congrArg (fun v => μ (evaluate I) b.strands y.strands v) (Prod.ext ih jh))

end StringDiagram.StructuralPath
end CatLib
