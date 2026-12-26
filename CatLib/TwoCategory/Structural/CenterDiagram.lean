/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:42:51 +08:00
-/
module

public import CatLib.TwoCategory.Structural.CentralLoops
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.CategoryTheory.Semisimple.Dominance
public import CatLib.TwoCategory.Classification.Spec
import CatLib.TwoCategory.Classification.Theorems

/-! # Centre diagrams for multifusion 2-categories

The two symmetric multifusion categories are the central loops and
the transparent loops. The functor between them is faithful and dominant.
On super fibre functors the variance reverses.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory CatLib.TwoCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
universe u

/-- A faithful dominant braided functor between symmetric multifusion categories.
Dominance here uses subquotients of images in CatLib's sense. -/
structure CenterDiagram (k : Type u) [Field k] where
  E : Type (u + 1)
  [catE : Category.{u} E]
  [mulE : MultifusionCategory k E]
  [symE : SymmetricCategory E]
  F : Type (u + 1)
  [catF : Category.{u} F]
  [mulF : MultifusionCategory k F]
  [symF : SymmetricCategory F]
  π : E ⥤ F
  [braided : π.Braided]
  [additive : π.Additive]
  [linear : π.Linear k]
  faithful : π.Faithful
  dominant : CatLib.IsDominant π

namespace CenterDiagram
attribute [instance] catE mulE symE catF mulF symF braided additive linear faithful

variable {k : Type u} [Field k] (D : CenterDiagram k)

theorem simple_dominant : DominantBySimpleSubobjects D.π :=
  (isDominant_iff_simples D.π (IsMultifusionCategory.semisimple (k := k))).mp D.dominant

/-- The classifying space of 2-categories with both centres marked and with
a specified monoidal comparison of the functors in the square. -/
abbrev markedSpace : SSet.{u+1} :=
  identificationSpace.{u,u} (k := k) D.π

/-- The functor on spectra induced by the centre diagram. -/
abbrev restriction : SuperFiberFunctor k D.F ⥤ SuperFiberFunctor k D.E :=
  SuperFiberFunctor.restrict D.π

end CenterDiagram

namespace IsMultifusion
variable {k : Type u} [Field k] {B : Type u} [Bicategory.{u,u} B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B} (h : IsMultifusion k G)

/-- A marking of both centres of the given Gray monoid. -/
structure Marking (D : CenterDiagram k) where
  central : h.grayCat.CentralFunctor D.E
  identification : Identification.{u,u} (k := k) D.π ⟨h.grayCat, central⟩

variable {h} {D : CenterDiagram k}

abbrev Marking.point (m : h.Marking D) : IdentifiedMultifusion.{u,u} (k := k) D.π :=
  ⟨⟨h.grayCat, m.central⟩, m.identification⟩

local instance : BraidedCategory (EndMonoidal G.unit) := G.braided

/-- A marking identifies the essential image on the right with exactly
CatLib's transparent loops. -/
theorem Marking.essImage (m : h.Marking D) :
    m.identification.centre.essImage =
      braidedCentralizer (⊤ : ObjectProperty (EndMonoidal G.unit)) :=
  m.identification.essImage_centre.trans h.loopCenter

theorem Marking.transparent_iff (m : h.Marking D) (X : EndMonoidal G.unit) :
    (∀ Y, Centralizes X Y) ↔ ∃ Y : D.F, Nonempty (m.identification.centre.obj Y ≅ X) := by
  change _ ↔ m.identification.centre.essImage X
  rw [m.essImage]
  exact ⟨fun hx Y _ => hx Y, fun hx Y => hx Y trivial⟩

/-- The equivalence on the left of the identifying square. -/
def Marking.centralEquiv (m : h.Marking D) : D.E ≌ h.CentralLoop :=
  let := m.identification.isEquivalence_lift
  m.central.lift.asEquivalence

/-- The functor on the right, landing in the actual transparent subcategory. -/
def Marking.transparent (m : h.Marking D) : D.F ⥤ MugerCenter (EndMonoidal G.unit) :=
  (braidedCentralizer ⊤).lift m.identification.centre (fun Y =>
    m.essImage ▸ m.identification.centre.obj_mem_essImage Y)

instance Marking.isEquivalence_transparent (m : h.Marking D) :
    m.transparent.IsEquivalence := by
  have := m.identification.centre_linear.2.2.1
  have := m.identification.centre_linear.2.2.2
  have : m.transparent.EssSurj := by
    refine ⟨fun X => ?_⟩
    obtain ⟨Y, ⟨e⟩⟩ := (m.transparent_iff X.obj).mp (fun Z => X.property Z trivial)
    exact ⟨Y, ⟨ObjectProperty.isoMk _ e⟩⟩
  unfold transparent at *
  exact {}

/-- The equivalence on the right of the identifying square. -/
def Marking.transparentEquiv (m : h.Marking D) : D.F ≌ MugerCenter (EndMonoidal G.unit) :=
  m.transparent.asEquivalence

/-- The central restriction square, before forgetting transparent structures. -/
def Marking.square (m : h.Marking D) :
    m.centralEquiv.functor ⋙ h.centerEval ≅ D.π ⋙ m.transparentEquiv.functor :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (m.identification.square.app X)) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    exact m.identification.square.hom.naturality f)

variable [IsAlgClosed k] [CharZero k]

/-- Every multifusion Gray monoid admits a centre diagram. -/
theorem exists_marking (h : IsMultifusion k G) :
    ∃ D : CenterDiagram k, Nonempty (h.Marking D) := by
  obtain ⟨E, cE, pE, lE, mE, sE, F, cF, pF, lF, mF, sF, π, bp, ap, lp, J,
      e, f, faithful, dominant, ⟨q⟩⟩ :=
    ((multifusionTwoCategory_classification_proved k).1 h.grayCat h.multifusion).2
  obtain ⟨rE⟩ := CatLib.AdmitsMultitensor.hasDuals (k := k) (C := E)
  obtain ⟨rF⟩ := CatLib.AdmitsMultitensor.hasDuals (k := k) (C := F)
  let := AdmitsMultifusion.withDuals k E
  let := AdmitsMultifusion.withDuals k F
  have d : CatLib.IsDominant π :=
    (isDominant_iff_simples π (IsMultifusionCategory.semisimple (k := k))).mpr dominant
  exact ⟨{ E, F, π, faithful, dominant := d }, ⟨⟨J, q⟩⟩⟩

/-- A super fibre functor on the central loops extends up to isomorphism
along the diagram. Restriction reflects equality of morphisms. -/
theorem Marking.restriction (m : h.Marking D) :
    D.restriction.EssSurj ∧ D.restriction.Faithful := by
  let := AdmitsMultifusion.ofExisting k D.E
  let := AdmitsMultifusion.ofExisting k D.F
  exact (multifusionTwoCategory_classification_proved k).2.1 D.E D.F D.π
    ⟨m.point.1, ⟨m.point.2⟩⟩

end IsMultifusion
end CatLib.TwoCategory.Gray
