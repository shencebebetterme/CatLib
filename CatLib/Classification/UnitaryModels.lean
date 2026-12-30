/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:20:59 +08:00
-/
module

public import CatLib.Classification.ModelClasses
public import CatLib.FusionCategory.Grothendieck.UnitaryClasses
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Classifying unitary fusion categories by explicit models

A necessary condition on pseudo-unitary realizations and a list of
unitary models realizing every admissible case identify the unitary
classes. Resizing the models lets the same list classify categories
in any two object and morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedHilbert.UnitaryModel
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
universe u v

variable (C : Type*) [Category* C] [FusionCategory ℂ C]

/-- The unitary representative can be chosen in prescribed object and
morphism universes independently of the category being classified. -/
theorem nonempty_iff_universes :
    Nonempty (UnitaryModel C) ↔ ∃ (D : Type u) (_ : CategoryTheory.Category.{v} D)
      (_ : UFC D), IsTensorEquivalent ℂ D C := by
  constructor
  · rintro ⟨U⟩
    obtain ⟨D,c,f,e,m,q⟩ := UnitaryFusionCategory.exists_model_in_universes.{u,v} U.Category
    exact ⟨D,c,f,(isTensorEquivalent_iff_unitary.mpr ⟨e.functor,m,q⟩).trans U.tensorEquivalent⟩
  · rintro ⟨_,_,_,e⟩
    exact of_tensor_equivalence e

/-- An explicit two-sided linear tensor equivalence. Its unit and
counit are monoidal for the displayed strong monoidal structures. -/
theorem nonempty_iff_equivalence :
    Nonempty (UnitaryModel C) ↔ ∃ (D : Type u) (_ : CategoryTheory.Category.{v} D)
      (_ : UFC D) (e : C ≌ D) (_ : e.functor.Monoidal) (_ : e.inverse.Monoidal),
      e.functor.Additive ∧ e.functor.Linear ℂ ∧ e.inverse.Additive ∧ e.inverse.Linear ℂ ∧
      e.IsMonoidal := by
  rw [nonempty_iff_universes.{u,v}]
  constructor
  · rintro ⟨D,c,f,r⟩
    obtain ⟨e,m,a,l⟩ := (isTensorEquivalent_iff ℂ C D).mp r.symm
    let := e.inverseMonoidal
    exact ⟨D,c,f,e,m,inferInstance,a,l,inferInstance,inferInstance,inferInstance⟩
  · rintro ⟨D,c,f,e,m,_,a,l,_⟩
    exact ⟨D,c,f,((isTensorEquivalent_iff ℂ C D).mpr ⟨e,m,a,l⟩).symm⟩

end CatLib.GradedHilbert.UnitaryModel

namespace CatLib.FusionTable.UnitaryRealization
open CategoryTheory TensorCategory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
universe u v

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d} {I : Type*}
    (U : I → UnitaryRealization h)

section
variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

theorem models_congr (e : IsTensorEquivalent ℂ C D) :
    (∃! i, IsTensorEquivalent ℂ (U i).C C) ↔ ∃! i, IsTensorEquivalent ℂ (U i).C D := by
  apply existsUnique_congr
  exact fun _ => ⟨fun f => f.trans e, fun f => f.trans e.symm⟩

variable {p : Prop} (necessary : IsPseudoUnitary C → p)

include necessary in
theorem recognition_iff (distinct : ∀ i j, IsTensorEquivalent ℂ (U i).C (U j).C ↔ i = j)
    (realizes : p → ∃ i, IsTensorEquivalent ℂ (U i).C C) :
    p ↔ ∃! i, IsTensorEquivalent ℂ (U i).C C := by
  constructor
  · intro hp
    obtain ⟨i,e⟩ := realizes hp
    exact ⟨i,e,fun j f => (distinct j i).mp (f.trans e.symm)⟩
  · rintro ⟨_,e,_⟩
    exact necessary (e.pseudoUnitary_iff.mp (CatLib.Unitary.pseudoUnitary _))

include necessary in
theorem unitary_iff (recognize : p ↔ ∃! i, IsTensorEquivalent ℂ (U i).C C) :
    Nonempty (UnitaryModel C) ↔ p := by
  refine ⟨fun h => necessary h.some.pseudoUnitary, fun hp => ?_⟩
  obtain ⟨i,e,_⟩ := recognize.mp hp
  exact UnitaryModel.of_tensor_equivalence e

end

/-- A classification up to tensor equivalence also detects the unique
model with a dagger-preserving equivalence and unitary tensorator. -/
theorem recognize_unitary {C : Type*} [Category* C] [UFC C]
    (r : IsPseudoUnitary C ↔ ∃! i, IsTensorEquivalent ℂ (U i).C C) :
    ∃! i, ∃ (F : (U i).C ⥤ C) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F :=
  (existsUnique_congr fun _ => isTensorEquivalent_iff_unitary).mp
    (r.mp (CatLib.Unitary.pseudoUnitary C))

theorem resized_models (P : UnitaryRealization.{u,v} h)
    (m : ∃! i, IsTensorEquivalent ℂ (U i).C P.C) :
    ∃! i, (tensorSetoid h).r (resize (U i)) P := by
  refine (existsUnique_congr (fun i => ?_)).mp m
  refine Iff.trans ?_ (Realization.tensorSetoid_iff _ _).symm
  exact ⟨fun e => (resize_equivalent (U i)).trans e,
    fun e => (resize_equivalent (U i)).symm.trans e⟩

/-- Labels of the unmarked unitary tensor classes, preserving the
direction of equivalence from the model to the input category. -/
def classesOfModels (m : ∀ P : UnitaryRealization.{u,v} h,
    ∃! i, IsTensorEquivalent ℂ (U i).C P.C) :
    Quotient (tensorSetoid.{u,v} h) ≃ I :=
  (ClassifiedBy.ofModels (fun i => resize (U i))
    (fun P => resized_models U P (m P))).labelsEquiv

end CatLib.FusionTable.UnitaryRealization
