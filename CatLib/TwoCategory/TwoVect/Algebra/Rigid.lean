/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:06:36 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Classification
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # The rigid part of the 2Vect algebra comparison

On the algebra side the condition is existence of duals for all objects
with respect to multiplication on exterior pairs. On the category side
it is existence of a multifusion structure with the given product.
This does not identify the rigidity condition with separability.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory

universe u
variable {k : Type u} [Field k]

namespace LinearMonoidal
variable {M N : LinearMonoidal k}

/-- Pull back the actual left and right duals along a comparison. -/
@[instance_reducible] def Comparison.rigid (e : Comparison M N) [RigidCategory N.base.carrier] :
    RigidCategory M.base.carrier :=
  rigidCategoryOfEquivalence e.equiv.toAdjunction

/-- The existence of duals is invariant under a linear monoidal equivalence. -/
theorem Comparison.rigid_iff (e : Comparison M N) :
    Nonempty (RigidCategory M.base.carrier) ↔ Nonempty (RigidCategory N.base.carrier) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨e.symm.rigid⟩
  · rintro ⟨r⟩
    exact ⟨e.rigid⟩

/-- With duals the induced tensor category is multifusion. -/
theorem isMultifusion (M : LinearMonoidal k) [RigidCategory M.base.carrier] :
    IsMultifusionCategory k M.base.carrier :=
  { M.base.finite, M.linear with semisimple := M.base.semisimple }

/-- The given tensor admits duals making this category multifusion. -/
def AdmitsMultifusion (M : LinearMonoidal k) : Prop :=
  ∃ _ : RigidCategory M.base.carrier, IsMultifusionCategory k M.base.carrier

theorem admitsMultifusion_iff (M : LinearMonoidal k) :
    M.AdmitsMultifusion ↔ Nonempty (RigidCategory M.base.carrier) :=
  ⟨fun ⟨r, _⟩ => ⟨r⟩, fun ⟨r⟩ => ⟨r, M.isMultifusion⟩⟩

/-- The multifusion condition descends to equivalence classes. -/
def multifusionClass : Quotient (setoid (k := k)) → Prop :=
  Quotient.lift AdmitsMultifusion (fun M N ⟨e⟩ =>
    propext (M.admitsMultifusion_iff.trans (e.rigid_iff.trans N.admitsMultifusion_iff.symm)))

end LinearMonoidal

variable [IsAlgClosed k]

/-- Existence of left and right duals for multiplication on exterior pairs. -/
def AlgebraObject.rigidClass : Quotient (AlgebraObject.setoid (k := k)) → Prop :=
  Quotient.lift (fun A => Nonempty (RigidCategory A.toMonoidal.base.carrier))
    (fun _ _ ⟨e⟩ => propext e.restrict.rigid_iff)

/-- The class correspondence restricts to rigid 2Vect algebras and
multifusion categories. The unit need not be simple. -/
def rigidAlgebraClassEquiv (k : Type u) [Field k] [IsAlgClosed k] :
    {q // AlgebraObject.rigidClass (k := k) q} ≃
      {q // LinearMonoidal.multifusionClass (k := k) q} :=
  (algebraClassEquiv k).subtypeEquiv
    (Quotient.ind fun A => A.toMonoidal.admitsMultifusion_iff.symm)

end CatLib.TwoCategory.TwoVect
