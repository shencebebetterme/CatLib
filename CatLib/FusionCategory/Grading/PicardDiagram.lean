/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:50:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductReindex
public import CatLib.FusionCategory.Grading.FixedExtension
public import CatLib.FusionCategory.Morita.BrauerPicardChart
public import CatLib.FusionCategory.Morita.BrauerPicardNerve
public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram
public import Mathlib.CategoryTheory.SingleObj

@[expose] public section

/-! # From graded products to coherent diagrams

We index edges by the opposite group so that composing two arrows
in the one-object category multiplies degrees from left to right.
The tensor product on the orthogonal sum reads back all five
associators in the comparison of pentagons.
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

namespace PicardMultiplication
local notation "J" => SingleObj Gᵐᵒᵖ
local notation "x₀" => SingleObj.star Gᵐᵒᵖ
local notation "S" => BrauerPicard.products k B
local notation "D" => BrauerPicard.pentagon k B

variable {P : PicardMultiplication k G B} {a : P.Reassociation}

/-- Read an arrow as a degree, in path order. -/
abbrev degree {i j : J} (f : i ⟶ j) : G := MulOpposite.unop (f : Gᵐᵒᵖ)

theorem degree_comp {i j l : J} {f : i ⟶ j} {g : j ⟶ l} {h : i ⟶ l}
    (e : f ≫ g = h) : degree f * degree g = degree h := by
  subst h
  rfl

namespace CompatibleReassociation
variable (v : P.CompatibleReassociation a)

/-- The nerve labels use the given balanced bifunctors and reassociations. -/
def diagramData : CategoricalGroup.Pentagon.DiagramData S J where
  obj f := ⟨P.piece (degree f), P.hasInverse _⟩
  comp p := P.productTo (degree_comp p)
  assoc p q r s :=
    let t := v.reindex (degree_comp p) (degree_comp q) (degree_comp r) (degree_comp s)
    ⟨t.choose,t.choose_spec.1⟩

variable {n : ℕ}

abbrev label (τ : ComposableArrows J n) (i j : Fin (n+1)) (p : i ≤ j) : G :=
  MulOpposite.unop (τ.map (homOfLE p) : Gᵐᵒᵖ)

theorem label_mul (σc : ComposableArrows J n) {i j l : Fin (n+1)} (p : i ≤ j) (q : j ≤ l) :
    label (G := G) σc i j p * label (G := G) σc j l q = label (G := G) σc i l (p.trans q) :=
  degree_comp (G := G) (CategoricalGroup.Pentagon.DiagramData.map_comp σc p q)


/-- Inclusions of the homogeneous pieces form a chart on every simplex. -/
def chart (v : P.CompatibleReassociation a) (σc : ComposableArrows J n) : (BrauerPicard.diagram (v.diagramData.onChain σc)).Chart (P.comparisons a).reassociation where
  F p := P.tag (label (G := G) σc _ _ p)
  μ {_ _ _} {p q} X Y := (P.tagProductIso (label_mul (G := G) σc p q)).app (X,Y)
  natural {_ _ _} {p q} _ _ _ _ f g :=
    (congrArg (· ≫ _) (P.presentation_map a f g)).trans
      ((P.tagProductIso (label_mul (G := G) σc p q)).hom.naturality (f ×ₘ g))
  assoc {_ _ _ _} {p q r} X Y Z :=
    (v.reindex (label_mul (G := G) σc p q) (label_mul (G := G) σc q r) (label_mul (G := G) σc (p.trans q) r)
      (label_mul (G := G) σc p (q.trans r))).choose_spec.2 X Y Z


theorem coherent_iff :
    v.diagramData.Coherent D ↔ ∀ Z, (P.comparisons a).reassociation.PentagonAt Z := by
  constructor
  · intro h
    rintro ⟨d,Z⟩ ⟨g,W⟩ ⟨b,X⟩ ⟨c,Y⟩
    let arrow : G → (x₀ ⟶ x₀) := MulOpposite.op
    let σc := ComposableArrows.mk₄ (arrow g) (arrow b) (arrow c) (arrow d)
    let p : (0 : Fin 5) ≤ 1 := by decide
    let q : (1 : Fin 5) ≤ 2 := by decide
    let r : (2 : Fin 5) ≤ 3 := by decide
    let s : (3 : Fin 5) ≤ 4 := by decide
    have : ((chart v σc).F (p.trans (q.trans (r.trans s)))).Faithful :=
      inferInstanceAs (P.tag (label (G := G) σc _ _ (p.trans (q.trans (r.trans s))))).Faithful
    apply ((chart v σc).pentagon_iff (p := p) (q := q) (r := r) (s := s) W X Y Z).mp
    let y := BrauerPicard.diagram (v.diagramData.onChain σc)
    have e : y.defect 0 1 2 3 4 = 1 := h σc p q r s
    have t := y.pentagon (p := p) (q := q) (r := r) (s := s) W X Y Z
    rw [e,one_smul] at t
    exact t.symm
  · intro h n σc i j l m o p q r s
    have : ((chart v σc).F (p.trans (q.trans (r.trans s)))).Faithful :=
      inferInstanceAs (P.tag (label (G := G) σc _ _ (p.trans (q.trans (r.trans s))))).Faithful
    let y := BrauerPicard.diagram (v.diagramData.onChain σc)
    apply y.defect_eq (p := p) (q := q) (r := r) (s := s)
    intro W X Y Z
    rw [one_smul]
    exact ((chart v σc).pentagon_iff W X Y Z).mpr (h _ _ _ _) |>.symm

end CompatibleReassociation

/-- The coherent diagram associated to an actual extension datum. -/
def CoherentReassociation.diagram (x : P.CoherentReassociation) : (D).Diagram J where
  toDiagramData := x.property.1.diagramData
  coherent := x.property.1.coherent_iff.mpr x.property.2

end PicardMultiplication
end CatLib
