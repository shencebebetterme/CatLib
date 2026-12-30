/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:10:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedCharge
public import CatLib.FusionCategory.Grading.ChargedClasses
public import CatLib.FusionCategory.Grading.CentralExtraction
public import CatLib.FusionCategory.Grading.CentralRealized

/-!
# Braided crossed extensions classified by charged Picard products

A central marking on the homogeneous category determines a crossed
extension. Conversely a marked crossed extension determines the charge
on the balanced multiplication. These operations give inverse maps on
classes for any braided fusion category, without assuming nondegeneracy.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Theorem 7.12, and quantum-topology 4934c65, R1132,
TensorCat/Picard/CrossedExtension/Statements.lean, copyright 2026 Anthropic
PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorFunctor (factorComposite)
open CategoryTheory MonoidalCategory FusionGrading PreservesHalfBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]

namespace FusionGrading.ChargedExtension
variable (X Y : ChargedExtension k G B) (E D : BraidedCrossedExtension k G B)

/-- A graded presentation of the crossed extension on the specified
pieces that identifies the marked half-braidings. -/
def Realizes : Prop :=
  ∃ r : X.fixed.2.system.Realization E.total.grading,
    Over r.functor X.fixed.2.neutralFunctor E.inclusion X.half E.markedHalf

/-- Existence of a charge on fixed-base multiplication data extracted
from an actual crossed extension. -/
theorem exists_extract (E : BraidedCrossedExtension k G B) :
    ∃ X : ChargedExtension k G B, X.Realizes E := by
  obtain ⟨Y,b,hb,r,h⟩ := E.exists_central_marking
  let a := Y.2.associator
  refine ⟨⟨Y,a.charge b hb,a.charge_positive b hb⟩,r,?_⟩
  change Over r.functor Y.2.neutralFunctor E.inclusion (a.half (a.charge b hb)) E.markedHalf
  rw [a.half_charge]
  exact h

variable {X Y E D}

/-- Forgetting the charge gives the original classification of marked
graded fusion categories on the same comparison functor. -/
theorem Realizes.forget (h : X.Realizes E) :
    X.fixed.realize.classOf = E.markedModel.classOf := by
  obtain ⟨r,i,hi,_⟩ := h
  refine (MarkedModel.classOf_eq_iff _ _).mpr ⟨r.extend,?_⟩
  let J := X.fixed.2.neutralFunctor
  let I := X.fixed.2.system.inclusion
  let F := r.extend.equiv.functor
  let : J.Monoidal := inferInstanceAs X.fixed.2.neutralFunctor.Monoidal
  let : I.Monoidal := inferInstanceAs X.fixed.2.system.inclusion.Monoidal
  let : F.Monoidal := r.extend.monoidal
  let t := Functor.isoWhiskerRight (J.leftUnitor) (I ⋙ F)
  let u := Functor.associator (𝟭 B ⋙ J) I F
  exact ⟨u ≪≫ t ≪≫ Functor.isoWhiskerLeft J r.restriction ≪≫ i,
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator (𝟭 B ⋙ J) I F).hom ≫
      Functor.whiskerRight J.leftUnitor.hom (I ⋙ F) ≫ Functor.whiskerLeft J r.restriction.hom ≫ i.hom))⟩

theorem Realizes.equivalent_iff (h : X.Realizes E) (w : Y.Realizes D) :
    E.IsEquivalent D ↔ X.Equivalent Y := by
  obtain ⟨r,i,_,hi⟩ := h
  obtain ⟨s,j,_,hj⟩ := w
  exact (E.isEquivalent_iff_graded D).trans
    ((r.centralComparison_iff s hi hj).trans (X.equivalent_iff Y).symm)

omit [Finite G] in
theorem Realizes.pull (h : X.Realizes E) (w : Y.Equivalent X) : Y.Realizes E := by
  obtain ⟨r,i,_,hi⟩ := h
  obtain ⟨p,j,_,hj⟩ := (Y.equivalent_iff X).mp w
  exact ⟨p.pull r,factorComposite j i,inferInstanceAs (factorComposite j i).hom.IsMonoidal,hj.trans hi⟩

variable [CharZero k] (X Y)

/-- Every charged product is realized by an actual crossed extension. -/
theorem exists_realization : ∃ E : BraidedCrossedExtension k G B, X.Realizes E :=
  X.fixed.exists_crossed X.half (X.fixed.2.associator.half_central X.charge X.positive)

def realize : BraidedCrossedExtension k G B := X.exists_realization.choose

theorem realizes : X.Realizes X.realize := X.exists_realization.choose_spec

theorem realize_eq_iff : X.realize.classOf = Y.realize.classOf ↔ X.Equivalent Y :=
  BraidedCrossedExtension.classOf_eq_iff.trans (X.realizes.equivalent_iff Y.realizes)

variable (k G B)

/-- Classification over the prescribed braided neutral category. -/
def classesEquiv : Classes k G B ≃ BraidedCrossedExtension.Classes k G B := by
  let f : Classes k G B → BraidedCrossedExtension.Classes k G B :=
    Quotient.lift (fun X => X.realize.classOf) (fun X Y => (X.realize_eq_iff Y).mpr)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun X Y h => Quotient.sound ((X.realize_eq_iff Y).mp h)
  · intro y
    refine Quotient.inductionOn y fun E => ?_
    obtain ⟨X,h⟩ := exists_extract E
    exact ⟨X.classOf,BraidedCrossedExtension.classOf_eq_iff.mpr
      ((X.realizes.equivalent_iff h).mpr (.refl _))⟩

variable {k G B} (E)

@[simp] theorem classesEquiv_classOf : classesEquiv k G B X.classOf = X.realize.classOf := rfl

/-- A class corresponds to precisely its presentations by actual homogeneous
components with the given central marking. -/
theorem classesEquiv_eq_iff :
    classesEquiv k G B X.classOf = E.classOf ↔ X.Realizes E := by
  rw [classesEquiv_classOf,BraidedCrossedExtension.classOf_eq_iff]
  constructor
  · intro e
    obtain ⟨Y,h⟩ := exists_extract E
    exact h.pull ((X.realizes.equivalent_iff h).mp e)
  · intro h
    exact (X.realizes.equivalent_iff h).mpr (.refl _)

theorem classesEquiv_symm_eq_iff :
    (classesEquiv k G B).symm E.classOf = X.classOf ↔ X.Realizes E :=
  (classesEquiv k G B).symm_apply_eq.trans (eq_comm.trans (X.classesEquiv_eq_iff E))

end FusionGrading.ChargedExtension
end CatLib
