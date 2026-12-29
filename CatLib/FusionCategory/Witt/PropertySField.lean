/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:27:21 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FieldRepresentatives
public import CatLib.FusionCategory.Witt.PropertySCoordinates
import CatLib.TensorCategory.Crossed.Support

/-! # Property S under change of ground field

Complete anisotropy follows from minimal dimension, and simplicity from
the order isomorphism on fusion subcategories. Thus change of scalars
matches the actual property S generators, their indices up to reversal,
and the individual integral or binary coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k]

theorem FusionTable.Relabels.simple_iff {l : Type*} [Field l] [IsAlgClosed l]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory l D]
    (r : FusionTable.Relabels (categoryRule k C) (categoryRule l D)) :
    (∀ S : ClosedSimpleClasses k C, S = trivial k ∨ S = ⊤) ↔
    (∀ T : ClosedSimpleClasses l D, T = trivial l ∨ T = ⊤) := by
  obtain ⟨e⟩ := r.subcategories
  have b : e (trivial l) = trivial k := by
    apply le_antisymm _ (trivial_le _)
    exact (e.monotone (trivial_le (e.symm (trivial k)))).trans (e.apply_symm_apply _).le
  constructor
  · intro h T
    exact (h (e T)).imp (fun u => e.injective (u.trans b.symm))
      (fun u => e.injective (u.trans e.map_top.symm))
  intro h S
  obtain ⟨T,rfl⟩ := e.surjective S
  exact (h T).imp (fun u => (congrArg e u).trans b) (fun u => (congrArg e u).trans e.map_top)

namespace Witt
variable [CharZero k]

omit [CharZero k] in
theorem Model.propertyS_iff (X : Model k) :
    X.PropertyS ↔ (∀ S : ClosedSimpleClasses k X.C, S = trivial k ∨ S = ⊤) ∧
      ¬ IsPointedTensorCategory (C:=X.C) ∧ IsCompletelyAnisotropic k X.C :=
  ⟨fun s => ⟨s.simple,s.nonpointed,s.anisotropic⟩,
    fun s => ⟨s.1,s.2.1,s.2.2⟩⟩

theorem Model.complexRepresentative_propertyS (X : Model k) :
    X.complexRepresentative.PropertyS ↔ X.PropertyS := by
  rw [Model.propertyS_iff,Model.propertyS_iff,
    X.complexRepresentative_anisotropic,X.complexRepresentative_pointed,
    X.complexRepresentative_rule.simple_iff]

variable (k)

theorem Model.overField_propertyS (Y : Model ℂ) :
    (Y.overField k).PropertyS ↔ Y.PropertyS := by
  rw [Model.propertyS_iff,Model.propertyS_iff,
    Y.overField_anisotropic k,Y.overField_pointed k,(Y.overField_rule k).simple_iff]

theorem fieldComparison_propertyS :
    (propertySSubgroup k).map (fieldComparison k).toAddMonoidHom = propertySSubgroup ℂ := by
  rw [propertySSubgroup,propertySSubgroup,AddMonoidHom.map_closure]
  apply congrArg AddSubgroup.closure
  ext x
  constructor
  · rintro ⟨_,⟨X,h,rfl⟩,rfl⟩
    exact ⟨_,X.complexRepresentative_propertyS.mpr h,X.complexRepresentative_class⟩
  rintro ⟨X,h,rfl⟩
  exact ⟨_,⟨_,(X.overField_propertyS k).mpr h,rfl⟩,X.overField_class k⟩

namespace PropertySProduct

/-- Index comparison is independent of the choice of orientation for
each cyclic summand. -/
def indexComparison : Index k ≃ Index ℂ where
  toFun := Quotient.map
    (fun X : {X : Model k // X.PropertyS} => ⟨_,X.val.complexRepresentative_propertyS.mpr X.property⟩) (by
      intro X Y u
      change classOf X.val.complexRepresentative = classOf Y.val.complexRepresentative ∨
        classOf X.val.complexRepresentative = -classOf Y.val.complexRepresentative
      rw [Model.complexRepresentative_class,Model.complexRepresentative_class,
        ← map_neg,(fieldComparison k).injective.eq_iff,(fieldComparison k).injective.eq_iff]
      exact u)
  invFun := Quotient.map
    (fun X : {X : Model ℂ // X.PropertyS} => ⟨_,(X.val.overField_propertyS k).mpr X.property⟩) (by
      intro X Y u
      change classOf (X.val.overField k) = classOf (Y.val.overField k) ∨
        classOf (X.val.overField k) = -classOf (Y.val.overField k)
      simp only [← (fieldComparison k).injective.eq_iff,map_neg,Model.overField_class]
      exact u)
  left_inv := by
    intro i
    induction i using Quotient.inductionOn with
    | _ X =>
      apply Quotient.sound
      exact .inl ((fieldComparison k).injective
        ((X.val.complexRepresentative.overField_class k).trans X.val.complexRepresentative_class))
  right_inv := by
    intro i
    induction i using Quotient.inductionOn with
    | _ X =>
      apply Quotient.sound
      exact .inl ((X.val.overField k).complexRepresentative_class.trans (X.val.overField_class k))

variable {k}

@[simp] theorem indexComparison_index {X : Model k} (s : X.PropertyS) :
    indexComparison k (index s) = index (X.complexRepresentative_propertyS.mpr s) := rfl

theorem modulus_index {X : Model k} (s : X.PropertyS) :
    modulus (index s) = addOrderOf (classOf X) := by
  rw [← order,← Nat.card_zmultiples,generator_cycle,Nat.card_zmultiples]

@[simp] theorem modulus_indexComparison (i : Index k) :
    modulus (indexComparison k i) = modulus i := by
  induction i using Quotient.inductionOn with
  | _ X =>
    change modulus (indexComparison k (index X.property)) = modulus (index X.property)
    rw [indexComparison_index,modulus_index,modulus_index,Model.complexRepresentative_class,
      AddEquiv.addOrderOf_eq]

theorem cycle_indexComparison (i : Index k) :
    (AddSubgroup.zmultiples (classOf (generator i))).map (fieldComparison k).toAddMonoidHom =
      AddSubgroup.zmultiples (classOf (generator (indexComparison k i))) := by
  induction i using Quotient.inductionOn with
  | _ X =>
    change (AddSubgroup.zmultiples (classOf (generator (index X.property)))).map _ =
      AddSubgroup.zmultiples (classOf (generator (indexComparison k (index X.property))))
    rw [indexComparison_index,generator_cycle,generator_cycle,AddMonoidHom.map_zmultiples,
      AddEquiv.coe_toAddMonoidHom,Model.complexRepresentative_class]

end PropertySProduct
end Witt
end CatLib
