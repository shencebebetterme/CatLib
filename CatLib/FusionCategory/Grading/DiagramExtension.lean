/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:54:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardDiagram

@[expose] public section

/-! # Recovering extension data from the nerve

The value on the identity edge is the regular bimodule. We do not
strictify the unit triangle. In particular this comparison also applies
before choosing a based representative of a homotopy class.
-/

noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BrauerPicard CategoricalGroup
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
  {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

namespace BrauerPicard

variable (k G B) in
/-- The diagrams on the one-object category whose neutral piece is regular. -/
abbrev RegularDiagram :=
  {x : (pentagon k B).Diagram (SingleObj Gᵐᵒᵖ) //
    x.obj (𝟙 (SingleObj.star Gᵐᵒᵖ)) = regular k B}

namespace RegularDiagram
local notation "J" => SingleObj Gᵐᵒᵖ
local notation "x₀" => SingleObj.star Gᵐᵒᵖ
local notation "S" => BrauerPicard.products k B
local notation "D" => BrauerPicard.pentagon k B

open PicardMultiplication

abbrev edge (g : G) : x₀ ⟶ x₀ := MulOpposite.op g

theorem edge_mul {g h m : G} (e : g*h = m) : edge g ≫ edge h = edge m := by
  subst m
  rfl

variable (x : RegularDiagram k G B)

/-- The triangles recover the actual relative tensor products. -/
def multiplication : PicardMultiplication k G B where
  piece g := (x.val.obj (edge g)).val
  one := congrArg Subtype.val x.property
  product g h := x.val.comp (edge_mul (rfl : g*h = _))

/-- A triangle with a fixed target degree is obtained by relabelling. -/
theorem productTo_eq {g h l : G} (e : g*h = l) :
    x.multiplication.productTo e = x.val.comp (edge_mul e) := by
  subst l
  rfl

theorem exists_cellTo {g h l i j t : G} (p : g*h = i) (q : h*l = j) (r : i*l = t) (s : g*j = t) :
    ∃ y : Cell (M := x.val.obj (edge g)) (N := x.val.obj (edge h)) (Q := x.val.obj (edge l))
      (L := x.val.obj (edge i)) (R := x.val.obj (edge j)) (P := x.val.obj (edge t))
      (x.multiplication.productTo p) (x.multiplication.productTo r)
      (x.multiplication.productTo q) (x.multiplication.productTo s),
      HEq y (x.val.assoc (edge_mul p) (edge_mul q) (edge_mul r) (edge_mul s)) := by
  exact CategoricalGroup.Pentagon.exists_cell_heq rfl rfl rfl rfl rfl rfl
    (heq_of_eq (x.productTo_eq p).symm) (heq_of_eq (x.productTo_eq r).symm)
    (heq_of_eq (x.productTo_eq q).symm) (heq_of_eq (x.productTo_eq s).symm)
    (x.val.assoc (edge_mul p) (edge_mul q) (edge_mul r) (edge_mul s))

/-- The tetrahedra prescribe the associators, including the middle
two balancing conditions. -/
def associator : x.multiplication.Reassociation :=
  fun g h l => (x.exists_cellTo (rfl : g*h = _) (rfl : h*l = _) (mul_assoc g h l) rfl).choose.val

theorem compatible : x.multiplication.CompatibleReassociation x.associator :=
  fun g h l => (x.exists_cellTo (rfl : g*h = _) (rfl : h*l = _) (mul_assoc g h l) rfl).choose.property

theorem reindex_heq {g h l i j t : G} (p : g*h = i) (q : h*l = j) (r : i*l = t) (s : g*j = t) :
    HEq (x.compatible.diagramData.assoc (edge_mul p) (edge_mul q) (edge_mul r) (edge_mul s))
      (x.val.assoc (edge_mul p) (edge_mul q) (edge_mul r) (edge_mul s)) := by
  subst i j
  subst s
  refine HEq.trans ?_ (x.exists_cellTo rfl rfl (mul_assoc g h l) rfl).choose_spec
  apply heq_of_eq
  apply Subtype.ext
  exact x.compatible.reindex_standard g h l

theorem recover : x.compatible.diagramData = x.val.toDiagramData := by
  refine CategoricalGroup.Pentagon.DiagramData.ext' (fun _ => rfl) ?_ ?_
  · intro i j l f g h p
    subst h
    rfl
  · intro i j l m f g h fg gh t p q r s
    exact x.reindex_heq (degree_comp (G := G) p) (degree_comp (G := G) q)
      (degree_comp (G := G) r) (degree_comp (G := G) s)

theorem coherent : ∀ Z, (x.multiplication.comparisons x.associator).reassociation.PentagonAt Z := by
  apply x.compatible.coherent_iff.mp
  rw [x.recover]
  exact x.val.coherent

/-- The actual extension data read from the simplices. -/
def extension : FusionGrading.FixedExtension k G B :=
  ⟨_, x.multiplication, rfl, x.associator, x.compatible, x.coherent⟩

end RegularDiagram
end BrauerPicard

namespace FusionGrading.FixedExtension

variable (X : FixedExtension k G B)

/-- The neutral edge is regular by the normalization of the products. -/
def diagram : RegularDiagram k G B :=
  ⟨X.2.associator.diagram,Subtype.ext X.2.products.one⟩

theorem extension_diagram : X.diagram.extension = X := by
  obtain ⟨c, P, e, a, v, h⟩ := X
  subst c
  let Y : FixedExtension k G B := ⟨_, P, rfl, a, v, h⟩
  have ha : Y.diagram.associator = a := by
    funext g b l
    let t := Y.diagram.exists_cellTo (rfl : g*b = _) (rfl : b*l = _) (mul_assoc g b l) rfl
    apply Eq.trans _ (v.reindex_standard g b l)
    exact congrArg Subtype.val (eq_of_heq t.choose_spec)
  exact congrArg (fun w : P.CoherentReassociation =>
    (⟨P.classOf,P,rfl,w⟩ : FixedExtension k G B)) (Subtype.ext ha)

theorem diagram_extension (x : RegularDiagram k G B) : x.extension.diagram = x := by
  exact Subtype.ext (CategoricalGroup.Pentagon.Diagram.toDiagramData_injective x.recover)

variable (k G B) in
/-- The correspondence before passing to equivalence classes. -/
def diagramEquiv : FixedExtension k G B ≃ RegularDiagram k G B where
  toFun := diagram
  invFun := RegularDiagram.extension
  left_inv := extension_diagram
  right_inv := diagram_extension

end FusionGrading.FixedExtension
end CatLib
