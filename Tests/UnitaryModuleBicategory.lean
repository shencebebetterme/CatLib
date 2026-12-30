/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:47:01 +08:00
-/
module

import CatLib.TwoCategory.Modules.Unitary.Diagrams
import CatLib.TwoCategory.Modules.Unitary.Recognition

/-! # Object universes, diagram comparisons and unitary adjoint equivalences -/

open CatLib CatLib.Unitary.Modules CatLib.TwoCategory
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
universe v u t
noncomputable section

variable {C : Type t} [Category.{v} C] [UFC C] {J : Type*} [Bicategory J]
  (T : J ⥤ᵖ ModCat.{v,u} ℂ C)

-- Every vertex can keep its object type, even for repeated vertices and
-- independently chosen object universes.
example :
    ∃ L : J ⥤ᵖ UnitaryModCat.{v,u} C,
      (∀ j, (L.obj j).base.carrier = (T.obj j).carrier) ∧
      ∃ η : L.comp (UnitaryModCat.forget C).toPseudofunctor ⟶ T,
        Bicategory.IsEquivalence η := by
  let P := fun j => UnitaryModCat.presentation (T.obj j)
  exact ⟨UnitaryModCat.diagram T P, fun j => UnitaryModCat.presentation_carrier (T.obj j),
    UnitaryModCat.diagramEvaluation T P, UnitaryModCat.diagramEvaluation_isEquivalence T P⟩

example (P : ∀ j, Presentation.{u} C (T.obj j)) (i : J) :
    (UnitaryModCat.diagramEvaluation T P).app i =
      (UnitaryModCat.comparison (P i)).hom := rfl

variable {M N : UnitaryModCat.{v,u} C}

example : CStarCategory (M ⟶ N) := inferInstance
example : FiniteAbelianCategory ℂ (M ⟶ N) := inferInstance
example (E : Bicategory.Equivalence M N) :
    (CStarBicategory.normalize E).hom = E.hom ∧
    (CStarBicategory.normalize E).inv = E.inv ∧
    IsUnitaryIso (CStarBicategory.normalize E).unit ∧
    IsUnitaryIso (CStarBicategory.normalize E).counit :=
  ⟨rfl,rfl,CStarBicategory.normalize_unit E,CStarBicategory.normalize_counit E⟩

variable {L R : J ⥤ᵖ UnitaryModCat.{v,u} C}

example : (Diagram.onHom (UnitaryModCat.forget C).toPseudofunctor L R).IsEquivalence :=
  inferInstance

-- The index is arbitrary. Only the naturality squares of the given
-- transformation need to be unitary.
example {η : L ⟶ R} (s : unitaryNaturality L R η)
    (h : ∀ i, (η.app i).obj.toFunctor.IsEquivalence) :
    ∃ ψ : R ⟶ L, unitaryNaturality R L ψ ∧
      ∃ (u : 𝟙 L ≅ η ≫ ψ) (v : ψ ≫ η ≅ 𝟙 R),
        (∀ i, IsUnitaryIso (UnitaryTransformation.isoAt u i)) ∧
        (∀ i, IsUnitaryIso (UnitaryTransformation.isoAt v i)) := by
  obtain ⟨E,rfl,g⟩ := (UnitaryModCat.pointwise_iff s).mp h
  exact ⟨E.inv,g.inverse,E.unit,E.counit,g.unit,g.counit⟩
