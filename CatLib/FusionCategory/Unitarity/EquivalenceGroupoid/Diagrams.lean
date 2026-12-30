/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:46:28 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Inverse
public import CatLib.TwoCategory.Diagram.Biequivalence

/-! # Simultaneous unitarization of tensor diagrams

Unitary structures can be fixed independently at the vertices. A
diagram then lifts with comparisons that are the identity functors at
the vertices. The indexing bicategory can have arbitrary relations and
coherent 2-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory Bicategory Pseudofunctor TwoCategory
open scoped Pseudofunctor.StrongTrans
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {b : Bool} {k : Arrows}

/-- Equip a vertex with the selected unitary structure. -/
def Obj.withStar (X : Obj.{v,u} b false k) (s : StarStructure X.carrier) :
    Obj.{v,u} b true k where
  carrier := X.carrier
  braid := X.braid
  possible := ⟨s⟩
  choice _ := s

/-- The original and lifted vertices compare by the identity functor. -/
theorem Obj.withStar_comparison (X : Obj.{v,u} b false k) (s : StarStructure X.carrier) :
    ∃ e : Bicategory.Equivalence (X.withStar s).forget X, e.hom.obj = 𝟭 X.carrier := by
  let f : Arrow (X.withStar s).forget X := {
    obj := (Arrow.id X).obj
    add := (Arrow.id X).add
    linear := (Arrow.id X).linear
    mon := (Arrow.id X).mon
    equiv := (Arrow.id X).equiv
    braided p := (Arrow.id X).braided p
    unitary h := Bool.noConfusion h }
  obtain ⟨e,h⟩ := (exists_equivalence_iff f).mpr (inferInstanceAs (𝟭 X.carrier).IsEquivalence)
  exact ⟨e,congrArg Arrow.obj h⟩

variable {J : Type*} [Bicategory J]

/-- Forgetting unitarity of arrows and of the chosen vertex structures
induces a biequivalence on diagrams of any shape. -/
theorem diagram_biequivalence (b : Bool) (k : Arrows) (J : Type*) [Bicategory J] :
    IsBiequivalence (Diagram.post (forget.{v,u} b k).toPseudofunctor J) := by
  let := biequivalence.{v,u} b k
  infer_instance

variable (T : J ⥤ᵖ Obj.{v,u} b false k)
    (s : ∀ j : J, StarStructure (T.obj j).carrier)

attribute [local instance] local_equivalence

/-- Simultaneously make every arrow and coherence cell unitary. -/
def unitaryDiagram : J ⥤ᵖ Obj.{v,u} b true k :=
  Diagram.lift (forget b k).toPseudofunctor T
    (fun j => (T.obj j).withStar (s j))
    (fun j => ((T.obj j).withStar_comparison (s j)).choose)

@[simp] theorem unitaryDiagram_obj (j : J) :
    (unitaryDiagram T s).obj j = (T.obj j).withStar (s j) := rfl

/-- The comparison to the given diagram is an equivalence and acts
by the identity on the underlying categories. -/
theorem simultaneous_comparison :
    ∃ η : (unitaryDiagram T s).comp (forget b k).toPseudofunctor ⟶ T,
      Bicategory.IsEquivalence η ∧ ∀ j : J, (η.app j).obj = 𝟭 (T.obj j).carrier := by
  let p := fun j => (T.obj j).withStar (s j)
  let e := fun j => ((T.obj j).withStar_comparison (s j)).choose
  exact ⟨Diagram.comparison (forget b k).toPseudofunctor T p e,
    Diagram.comparison_isEquivalence _ _ _ _,
    fun j => ((T.obj j).withStar_comparison (s j)).choose_spec⟩

end CatLib.Unitary.EquivalenceGroupoid
