/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 12:53:15 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleCategories
public import CatLib.FusionCategory.ModuleSupport
public import CatLib.TensorCategory.Module.RestrictionEquivalence

/-! # Tensor autoequivalences permute semisimple module classes

The underlying category of a restricted module is unchanged.
An equivalence between restricted modules extends to the original actions,
so the resulting map on the finite set of classes is a permutation.
-/

@[expose] public section
noncomputable section

namespace CatLib.SemisimpleModuleModel
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k]
    {A B : Type*} [Category* A] [Category* B] [FusionCategory k A] [FusionCategory k B]
    (F : A ⥤ B) [F.Monoidal] [F.IsEquivalence] [F.Linear k] [F.Additive]
    (M N : SemisimpleModuleModel.{v} k B)

/-- Pull back the action along a tensor equivalence. -/
def restrict : SemisimpleModuleModel.{v} k A := by
  have reach (s t : SimpleClass M.carrier) :
      ∃ (X : A) (f : F.obj X ⊙ₗ s.rep ⟶ t.rep), Epi f := by
    obtain ⟨Y,f,ef⟩ := M.indecomposable.exists_translate_epi M.semisimple s t
    let i := (actionRight B s.rep).mapIso (F.objObjPreimageIso Y)
    exact ⟨F.objPreimage Y, i.hom ≫ f, inferInstanceAs (Epi (i.hom ≫ f))⟩
  letI := RestrictAction.action F M.carrier
  letI := RestrictAction.linear (M := M.carrier) F k
  exact ⟨M.carrier, M.semisimple, M.nonzero,
    indecomposable_of_simple_quotients M.semisimple reach⟩

/-- The bijection of module structures on a functor preserves equivalences. -/
theorem restrict_equivalent_iff :
    Nonempty (ModuleEquivalence A (M.restrict F).carrier (N.restrict F).carrier) ↔
    Nonempty (ModuleEquivalence B M.carrier N.carrier) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨{ toModuleFunctor := RestrictAction.extend (M := M.carrier) (N := N.carrier) F E.toModuleFunctor,
             isEquivalence := E.isEquivalence }⟩
  · rintro ⟨E⟩
    exact ⟨{ toModuleFunctor := RestrictAction.restrict (M := M.carrier) (N := N.carrier) F E.toModuleFunctor,
             isEquivalence := E.isEquivalence }⟩

variable (k) in
/-- Restriction on equivalence classes. -/
def restrictClasses :
    Quotient (moduleSetoid.{v} k B) → Quotient (moduleSetoid.{v} k A) :=
  Quotient.map (restrict F) fun M N => (restrict_equivalent_iff F M N).mpr

variable (k) in
theorem restrictClasses_injective : Function.Injective (restrictClasses.{_,v} k F) := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ M N => exact fun eq => Quotient.sound ((restrict_equivalent_iff F M N).mp (Quotient.exact eq))

variable (k) [CharZero k]
variable (T : B ⥤ B) [T.Monoidal] [T.IsEquivalence] [T.Linear k] [T.Additive]

/-- A tensor autoequivalence permutes the module equivalence classes. -/
def restrictPerm : Equiv.Perm (Quotient (moduleSetoid.{v} k B)) :=
  Equiv.ofBijective (restrictClasses k T) (by
    let := finite_classes.{v} k B
    exact Finite.injective_iff_bijective.mp (restrictClasses_injective k T))

end CatLib.SemisimpleModuleModel
