/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:44:20 +08:00
-/
module

public import CatLib.TwoCategory.Structural.CenterDiagram
public import CatLib.TensorCategory.Semisimple.Faithful
public import Canon.HigherFusion.FusionTwo.Classification.WittClass
import Canon.HigherFusion.FusionTwo.Classification.Proofs

/-! # The classification of marked multifusion 2-categories

Décoppet–Huston–Johnson-Freyd–Nikshych–Penneys–Plavnik–Reutter–Yu.
A single pair of Kan models and a single Witt-class map work for every
centre diagram. Markings include the compatibility of both centre
equivalences, so the pullback is a homotopy pullback.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory HigherFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

/-- A Kan model for the nondegenerate and Witt superspaces, together
with the class map and its uniqueness up to equivariant homotopy. -/
structure WittModel (k : Type u) [Field k] where
  B : Superspace.{u+1}
  W : Superspace.{u+1}
  [kanB : SSet.KanComplex B.X]
  [kanW : SSet.KanComplex W.X]
  v : nondegenerateSpace k ⟶ B
  w : witt k ⟶ W
  Br : B ⟶ W
  equivB : HigherCat.IsEquivariantWeakEquivalence v
  equivW : HigherCat.IsEquivariantWeakEquivalence w
  isClass : IsWittClass v w Br
  unique : ∀ Br' : B ⟶ W, IsWittClass v w Br' → Superspace.Homotopic Br Br'

namespace WittModel
attribute [instance] kanB kanW
variable {k : Type u} [Field k] (M : WittModel k)

/-- Delphic squares over a centre diagram, with the specified homotopy
from the Witt class to the restricted Witt family. -/
abbrev squares (D : CenterDiagram k) : SSet.{u+1} :=
  HigherCat.hoPullback (Superspace.mapSpacePost (spec k D.F) M.Br)
    (Superspace.mapSpacePre (specMap D.π) M.W)

/-- The comparison is simultaneous for all faithful dominant diagrams. -/
def Classifies : Prop := ∀ D : CenterDiagram k,
  ∃ f : D.markedSpace ⟶ M.squares D, HigherCat.IsWeakEquivalence f

/-- Classification over an algebraically closed field of characteristic zero.
The marked models on the left have the same universe as the field. -/
theorem classification (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ M : WittModel k, M.Classifies := by
  obtain ⟨B, W, kb, kw, v, w, Br, equivB, equivW, isClass, unique, compare⟩ :=
    (multifusionTwoCategory_classification_proved k).2.2
  refine ⟨{ B, W, v, w, Br, equivB, equivW, isClass, unique }, fun D => ?_⟩
  let := QuantumTopology.isMultifusion k D.E
  let := QuantumTopology.isMultifusion k D.F
  exact compare D.E D.F D.π D.faithful D.simple_dominant

end WittModel

namespace IsMultifusion
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u} [Bicategory.{u,u} B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B}

/-- Apply the common classification to a given CatLib multifusion 2-category.
The marking exhibits it as an object of the nerve on the left. -/
theorem classification (h : IsMultifusion k G) :
    ∃ (D : CenterDiagram k) (_ : h.Marking D) (M : WittModel k),
      D.restriction.EssSurj ∧ D.restriction.Faithful ∧ M.Classifies ∧
      ∃ f : D.markedSpace ⟶ M.squares D, HigherCat.IsWeakEquivalence f := by
  obtain ⟨D, ⟨m⟩⟩ := h.exists_marking
  obtain ⟨M, hm⟩ := WittModel.classification k
  exact ⟨D, m, M, m.restriction.1, m.restriction.2, hm, hm D⟩

end IsMultifusion

namespace IsFusion
open MonoidalCategory

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [Bicategory.{u,u} B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B} (h : IsFusion k G)

/-- For a fusion 2-category both ends of any identifying diagram are fusion.
The right embedding first reflects scalar endomorphisms at the tensor unit,
and then the faithful functor in the diagram reflects them again. -/
theorem fusion_centers {D : CenterDiagram k} (m : h.toIsMultifusion.Marking D) :
    IsFusionCategory k D.E ∧ IsFusionCategory k D.F := by
  have := m.identification.centre_linear.2.1
  have := m.identification.centre_linear.2.2.2
  let := m.identification.centreBraided.toMonoidal
  have f : IsFusionCategory k D.F :=
    isFusion_of_faithful m.identification.centre h.omega.1.unit_scalars
  exact ⟨isFusion_of_faithful D.π f.unit_scalars, f⟩

theorem classification [CharZero k] :
    ∃ (D : CenterDiagram k) (_ : h.toIsMultifusion.Marking D) (M : WittModel k),
      IsFusionCategory k D.E ∧ IsFusionCategory k D.F ∧
      D.restriction.EssSurj ∧ D.restriction.Faithful ∧ M.Classifies ∧
      ∃ f : D.markedSpace ⟶ M.squares D, HigherCat.IsWeakEquivalence f := by
  obtain ⟨D, m, M, r⟩ := h.toIsMultifusion.classification
  exact ⟨D, m, M, (h.fusion_centers m).1, (h.fusion_centers m).2, r⟩

end IsFusion
end CatLib.TwoCategory.Gray
