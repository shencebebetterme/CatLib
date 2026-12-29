/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 12:53:15 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleCategories
public import CatLib.FusionCategory.ModuleSupport
public import CatLib.TensorCategory.Module.RestrictionEquivalence

/-! # Changing the acting fusion category by a tensor equivalence

The underlying category of a restricted module is unchanged.
An equivalence between restricted modules extends to the original actions,
so restriction gives injections both ways between finite sets of classes.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace RestrictAction
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (F : A ⥤ B) [F.Monoidal] {M N : Type*} [Category* M] [Category* N]
    [MonoidalLeftAction B M] [MonoidalLeftAction B N]

/-- Essential surjectivity preserves the orbit of each simple object. -/
theorem indecomposable [F.EssSurj] [Abelian M] (ss : ∀ m : M, IsFiniteSemisimple m)
    (h : IsIndecomposableSemisimpleAction (C := B) (M := M)) :
    letI := action F M
    IsIndecomposableSemisimpleAction (C := A) (M := M) := by
  let := action F M
  apply indecomposable_of_simple_quotients ss
  intro s t
  obtain ⟨Y,f,ef⟩ := h.exists_translate_epi ss s t
  let i := (actionRight B s.rep).mapIso (F.objObjPreimageIso Y)
  exact ⟨F.objPreimage Y, i.hom ≫ f, inferInstanceAs (Epi (i.hom ≫ f))⟩

/-- Restriction preserves and reflects module equivalences, even between
modules with objects and morphisms in different universes. -/
theorem equivalent_iff [F.IsEquivalence] :
    letI := action F M
    letI := action F N
    Nonempty (ModuleEquivalence A M N) ↔ Nonempty (ModuleEquivalence B M N) := by
  let := action F M
  let := action F N
  constructor
  · rintro ⟨E⟩
    exact ⟨{ toModuleFunctor := extend (M := M) (N := N) F E.toModuleFunctor,
             isEquivalence := E.isEquivalence }⟩
  · rintro ⟨E⟩
    exact ⟨{ toModuleFunctor := restrict F E.toModuleFunctor,
             isEquivalence := E.isEquivalence }⟩

end RestrictAction
namespace SemisimpleModuleModel
universe u v
variable {k : Type u} [Field k]
    {A B : Type*} [Category* A] [Category* B] [FusionCategory k A] [FusionCategory k B]
    (F : A ⥤ B) [F.Monoidal] [F.IsEquivalence] [F.Linear k] [F.Additive]
    (M N : SemisimpleModuleModel.{v} k B)

/-- Pull back the action along a tensor equivalence. -/
def restrict : SemisimpleModuleModel.{v} k A := by
  letI := RestrictAction.action F M.carrier
  letI := RestrictAction.linear (M := M.carrier) F k
  exact ⟨M.carrier, M.semisimple, M.nonzero,
    RestrictAction.indecomposable F M.semisimple M.indecomposable⟩

/-- The bijection of module structures on a functor preserves equivalences. -/
theorem restrict_equivalent_iff :
    Nonempty (ModuleEquivalence A (M.restrict F).carrier (N.restrict F).carrier) ↔
    Nonempty (ModuleEquivalence B M.carrier N.carrier) :=
  RestrictAction.equivalent_iff (M := M.carrier) (N := N.carrier) F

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

variable (k) [IsAlgClosed k] [CharZero k]
/-- Restricting the action along a tensor equivalence gives a bijection
on classes, with no resizing of the underlying module category. -/
def restrictClassesEquiv :
    Quotient (moduleSetoid.{v} k B) ≃ Quotient (moduleSetoid.{v} k A) :=
  Equiv.ofBijective (restrictClasses k F) (by
    let := finite_classes.{v} k A
    let : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
    let : F.asEquivalence.functor.Linear k := ‹F.Linear k›
    let := F.asEquivalence.inverseMonoidal
    let := Functor.additive_of_preserves_binary_products F.asEquivalence.inverse
    let := Equivalence.inverseLinear k F.asEquivalence
    have inj := restrictClasses_injective.{_,v} k F
    have rev := restrictClasses_injective.{_,v} k F.asEquivalence.inverse
    have surj := (Finite.injective_iff_bijective.mp (inj.comp rev)).2
    exact ⟨inj, Function.Surjective.of_comp surj⟩)

/-- The restricted model has the same underlying category and hence the
same rank as the original one. -/
@[simp] theorem restrictClassesEquiv_mk :
    restrictClassesEquiv k F (Quotient.mk _ M) = Quotient.mk _ (M.restrict F) := rfl

/-- A tensor autoequivalence permutes the module equivalence classes. -/
def restrictPerm (T : B ⥤ B) [T.Monoidal] [T.IsEquivalence] [T.Linear k] [T.Additive] :
    Equiv.Perm (Quotient (moduleSetoid.{v} k B)) :=
  restrictClassesEquiv k T

end SemisimpleModuleModel
end CatLib
