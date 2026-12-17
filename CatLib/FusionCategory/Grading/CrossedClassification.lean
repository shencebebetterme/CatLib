/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:37:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedExtension

/-! # Crossed product classes from homogeneous multiplications

The crossed property can be imposed on either side of the classification
of faithful gradings. The data side only uses products and comparisons
on homogeneous objects. See Galindo, *Crossed product tensor categories*, §6.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G]
variable [IsAlgClosed k]

section
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] {γ : FusionGrading k C G} {δ : FusionGrading k D G}

theorem GradedEquivalence.strong (e : γ.GradedEquivalence δ) (h : γ.IsStrong) : δ.IsStrong := by
  apply δ.strong_iff.mpr
  intro g
  obtain ⟨X,hx,a⟩ := h.invertible g
  exact ⟨_,e.preserves g X hx,a.map e.equiv.functor⟩

theorem GradedEquivalence.strong_iff (e : γ.GradedEquivalence δ) : γ.IsStrong ↔ δ.IsStrong :=
  ⟨e.strong,e.symm.strong⟩

end

variable [Finite G]

def crossed : Classes k G → Prop :=
  Quotient.lift (fun X => X.grading.IsStrong) (by
    rintro X Y ⟨e⟩
    exact propext e.strong_iff)

def crossedData : BrauerPicardClasses k G → Prop :=
  Quotient.lift (fun X => X.extension.products.IsCrossed) (by
    rintro X Y h
    obtain ⟨e⟩ := (X.comparison_iff Y).mp h
    exact propext (X.extension.crossed_iff.trans (e.strong_iff.trans Y.extension.crossed_iff.symm)))

theorem crossed_classification_iff (x : Classes k G) :
    crossed x ↔ crossedData (brauerPicardClassification k G x) := by
  induction x using Quotient.ind with
  | _ X => exact X.reconstruction.strong_iff.symm.trans X.extract.extension.crossed_iff.symm

variable (k G) in
/-- Crossed products up to graded equivalence correspond to coherent
Brauer–Picard multiplications with surjective degree translations. -/
def crossedClassification : {x : Classes k G // crossed x} ≃
    {x : BrauerPicardClasses k G // crossedData x} :=
  (brauerPicardClassification k G).subtypeEquiv crossed_classification_iff

@[simp] theorem crossedClassification_apply (X : Model k G) (s : X.grading.IsStrong) :
    (crossedClassification k G ⟨X.classOf,s⟩).val = X.extract.classOf := rfl

@[simp] theorem crossedClassification_symm_apply (X : BrauerPicardData k G)
    (s : X.extension.products.IsCrossed) :
    ((crossedClassification k G).symm ⟨X.classOf,s⟩).val = X.realize.classOf := rfl

end CatLib.FusionGrading
