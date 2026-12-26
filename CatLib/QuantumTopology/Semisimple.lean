/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:22:27 +08:00
-/
module

public import CatLib.TwoCategory.Semisimple
public import Canon.CategoryTheory.Bicategory.Linear.Additive
public import Canon.CategoryTheory.Bicategory.Linear.Basic
public import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension

/-! # Finite semisimplicity of the original hom categories

We retain CatLib's abelian and linear structures. The comparison uses
the chosen biproduct of each decomposition and sends a simple isomorphism
class to the CatLib label of its representative.
-/

@[expose] public section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
namespace CatLib.QuantumTopology
open CategoryTheory Limits

/-- Labels obtained by restricting the quotient of all objects to simple
classes agree with the quotient formed inside the simple objects. -/
noncomputable def quotientLabels (C : Type*) [Category C] [HasZeroMorphisms C] :
    {x : Quotient (isIsomorphicSetoid C) // Simple x.out} ≃ SimpleClass C where
  toFun x := @SimpleClass.of C _ _ x.1.out x.2
  invFun i := by
    let a : Quotient (isIsomorphicSetoid C) := ⟦i.rep⟧
    have e : Nonempty (a.out ≅ i.rep) := Quotient.exact (Quotient.out_eq a)
    exact ⟨a, Simple.of_iso e.some⟩
  left_inv x := by
    have := x.2
    apply Subtype.ext
    exact (Quotient.sound (s := isIsomorphicSetoid C) ⟨SimpleClass.repOfIso x.1.out⟩).trans (Quotient.out_eq x.1)
  right_inv i := by
    let a : Quotient (isIsomorphicSetoid C) := ⟦i.rep⟧
    have e : Nonempty (a.out ≅ i.rep) := Quotient.exact (Quotient.out_eq a)
    have := Simple.of_iso e.some
    exact (SimpleClass.of_eq_iff.mpr e).trans (SimpleClass.of_rep i)

variable (k : Type*) [Field k]

theorem finiteSemisimple (C : Type*) [Category C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] (h : ∀ X : C, IsFiniteSemisimple X) :
    CategoryTheory.IsFiniteSemisimpleCategory C k where
  isSemisimpleObject M := by
    obtain ⟨n, S, hS, ⟨e⟩⟩ := h M
    exact ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e.symm⟩⟩
  comp_ne_zero {K L M} _ _ _ {f g} hf hg := by
    let := isIso_of_hom_simple hf
    exact fun e => hg ((cancel_epi f).mp (e.trans (comp_zero ..).symm))
  toHasFiniteBiproducts := inferInstance
  toIsIdempotentComplete := inferInstance
  finiteDimensional_hom := LocallyFinite.hom_finite (k := k)
  finite_simpleClasses := by
    let := SimpleClass.fintype k C
    exact Finite.of_equiv (SimpleClass C) (quotientLabels C).symm

end CatLib.QuantumTopology

namespace CatLib.TwoCategory
open CategoryTheory

variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]

theorem LocallyAdditive.toIsLocallyAdditive [LocallyAdditive B] :
    Bicategory.IsLocallyAdditive B where
  homBiproducts _ _ := inferInstance
  whiskerLeft_add := LocallyAdditive.whiskerLeft_add
  add_whiskerRight := LocallyAdditive.add_whiskerRight

namespace LocallyFiniteSemisimple
variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

theorem homSemisimple (X Y : B) : IsFiniteSemisimpleCategory (X ⟶ Y) k := by
  let := finite (k := k) X Y
  exact QuantumTopology.finiteSemisimple k _ (semisimple (k := k))

theorem bicategoryLocallyLinear : Bicategory.LocallyLinear k B where
  homFinite X Y := ⟨(homSemisimple k X Y).finiteDimensional_hom⟩
  whiskerLeft_add := LocallyAdditive.whiskerLeft_add
  add_whiskerRight := LocallyAdditive.add_whiskerRight
  whiskerLeft_smul := LocallyLinear.whiskerLeft_smul (k := k)
  smul_whiskerRight := LocallyLinear.smul_whiskerRight (k := k)

end LocallyFiniteSemisimple
end CatLib.TwoCategory
