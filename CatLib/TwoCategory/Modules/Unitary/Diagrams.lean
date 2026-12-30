/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:34:52 +08:00
-/
module

public import CatLib.TwoCategory.Diagram.Biequivalence
public import CatLib.TwoCategory.Diagram.Linearity
public import CatLib.TwoCategory.Modules.Unitary.Coherent
public import CatLib.TwoCategory.PresentationComparison

/-! # Simultaneous unitary presentations of diagrams

A diagram of finite semisimple module categories admits arbitrary choices
of unitary models at its vertices. All arrows lift to dagger functors with
unitary lineators, and the specified comparisons are pseudonatural.
Transformations between lifted diagrams are themselves composed of such
unitary functors. Modifications remain unrestricted module transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.UnitaryModCat
open CategoryTheory Bicategory Pseudofunctor MonoidalCategory Unitary.Modules
open scoped Pseudofunctor.StrongTrans
universe v u t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type t} [Category.{v} C] [UFC C] {J : Type*} [Bicategory J]

/-- The forgetful map induces a biequivalence on the full bicategories
of diagrams, pseudonatural transformations and modifications. -/
theorem diagram_biequivalence (C : Type t) [Category.{v} C] [UFC C]
    (J : Type*) [Bicategory J] :
    IsBiequivalence (Diagram.post (forget.{v,u} C).toPseudofunctor J) :=
  inferInstance

theorem diagram_equivalent_iff (L R : J ⥤ᵖ UnitaryModCat.{v,u} C) :
    Nonempty (Bicategory.Equivalence (L.comp (forget C).toPseudofunctor)
      (R.comp (forget C).toPseudofunctor)) ↔ Nonempty (Bicategory.Equivalence L R) :=
  Diagram.equivalent_iff _ _ _

variable (T : J ⥤ᵖ ModCat.{v,u} ℂ C)
  (P : ∀ j, Presentation.{u} C (T.obj j))

/-- Present each vertex separately, even if the original diagram
identifies some vertices. -/
def diagram : J ⥤ᵖ UnitaryModCat.{v,u} C :=
  Diagram.lift (forget C).toPseudofunctor T (fun j => ofPresentation (P j))
    (fun j => comparison (P j))

@[simp] theorem diagram_obj (j : J) :
    (diagram T P).obj j = ofPresentation (P j) := rfl

/-- The specified presentations form a pseudonatural transformation. -/
def diagramEvaluation :
    (diagram T P).comp (forget C).toPseudofunctor ⟶ T :=
  Diagram.comparison (forget C).toPseudofunctor T (fun j => ofPresentation (P j))
    (fun j => comparison (P j))

@[simp] theorem diagramEvaluation_app (j : J) :
    (diagramEvaluation T P).app j = (comparison (P j)).hom := rfl

theorem diagramEvaluation_isEquivalence : Bicategory.IsEquivalence (diagramEvaluation T P) :=
  Diagram.comparison_isEquivalence (forget C).toPseudofunctor T
    (fun j => ofPresentation (P j)) (fun j => comparison (P j))

/-- Every other presentation is equivalent by an equivalence compatible
with the two comparisons to the algebraic diagram. -/
theorem exists_equivalence_over {L : J ⥤ᵖ UnitaryModCat.{v,u} C}
    {η : L.comp (forget C).toPseudofunctor ⟶ T} (h : Bicategory.IsEquivalence η) :
    ∃ E : Bicategory.Equivalence L (diagram T P),
      Nonempty ((Diagram.onHom (forget C).toPseudofunctor L (diagram T P)).obj E.hom ≫
        diagramEvaluation T P ≅ η) :=
  TwoCategory.exists_equivalence_over (Diagram.post (forget C).toPseudofunctor J)
    (fun _ _ => inferInstance) (a := L) (b := diagram T P) (w := T)
    (x := η) (y := diagramEvaluation T P) h (diagramEvaluation_isEquivalence T P)

/-- An invertible modification between two comparisons is uniquely
determined by compatibility over the algebraic diagram. -/
theorem existsUnique_comparison {L : J ⥤ᵖ UnitaryModCat.{v,u} C}
    {η : L.comp (forget C).toPseudofunctor ⟶ T} {f g : L ⟶ diagram T P}
    (i : (Diagram.onHom (forget C).toPseudofunctor L (diagram T P)).obj f ≫
      diagramEvaluation T P ≅ η)
    (j : (Diagram.onHom (forget C).toPseudofunctor L (diagram T P)).obj g ≫
      diagramEvaluation T P ≅ η) :
    ∃! m : f ≅ g, (Diagram.onHom (forget C).toPseudofunctor L (diagram T P)).map m.hom ▷
      diagramEvaluation T P ≫ j.hom = i.hom :=
  TwoCategory.existsUnique_iso_over (Diagram.post (forget C).toPseudofunctor J)
    (a := L) (b := diagram T P) (w := T) (x := η) (y := diagramEvaluation T P)
    (diagramEvaluation_isEquivalence T P) (f := f) (g := g) i j

variable [∀ i j : J, Preadditive (i ⟶ j)] (i j : J)

instance diagram_additive [(T.mapFunctor i j).Additive] :
    ((diagram T P).mapFunctor i j).Additive := by
  unfold diagram
  infer_instance

instance diagram_linear [∀ i j : J, Linear ℂ (i ⟶ j)] [(T.mapFunctor i j).Linear ℂ] :
    ((diagram T P).mapFunctor i j).Linear ℂ := by
  unfold diagram
  infer_instance

end CatLib.TwoCategory.UnitaryModCat
