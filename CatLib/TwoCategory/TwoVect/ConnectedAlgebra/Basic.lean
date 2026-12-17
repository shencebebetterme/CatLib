/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:18:09 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Connected algebras in 2Vect

Décoppet, *Rigid and Separable Algebras in Fusion 2-Categories*,
arXiv:2205.06453, Definition 3.2.1 and Example 3.2.2.
Connectivity is simplicity in the hom category out of Vect. The line
equivalence identifies it with simplicity of the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory

universe u
variable {k : Type u} [Field k]

namespace LinearMonoidal
variable {M N : LinearMonoidal k}

/-- A strong monoidal equivalence preserves and reflects simplicity of
the unit via its comparison `𝟙 ≅ F(𝟙)`. -/
theorem Comparison.simpleUnit_iff (e : Comparison M N) :
    Simple (𝟙_ M.base.carrier) ↔ Simple (𝟙_ N.base.carrier) :=
  (simple_obj_iff e.equiv.functor _).symm.trans
    (Simple.iff_of_iso (Functor.Monoidal.εIso e.equiv.functor).symm)

variable [IsAlgClosed k] (M : LinearMonoidal k)

/-- For a rigid product the category is fusion exactly when the unit is
simple. Schur's lemma supplies the scalar endomorphism condition. -/
theorem simpleUnit_iff_fusion [RigidCategory M.base.carrier] :
    Simple (𝟙_ M.base.carrier) ↔ IsFusionCategory k M.base.carrier := by
  constructor
  · intro h
    exact { M.isMultifusion with
      unit_scalars := split_of_isAlgClosed M.base.carrier k (𝟙_ M.base.carrier) }
  · intro h
    let := FusionCategory.ofExisting k M.base.carrier
    exact RingCategory.simpleUnit k

/-- The fixed multiplication can be equipped with duals making it fusion. -/
def AdmitsFusion : Prop :=
  ∃ _ : RigidCategory M.base.carrier, IsFusionCategory k M.base.carrier

theorem admitsFusion_iff : M.AdmitsFusion ↔
    Nonempty (RigidCategory M.base.carrier) ∧ Simple (𝟙_ M.base.carrier) :=
  ⟨fun ⟨r,h⟩ => ⟨⟨r⟩, M.simpleUnit_iff_fusion.mpr h⟩,
    fun ⟨⟨r⟩,h⟩ => ⟨r, M.simpleUnit_iff_fusion.mp h⟩⟩

/-- Fusion descends to linear monoidal equivalence classes. -/
def fusionClass : Quotient (setoid (k := k)) → Prop :=
  Quotient.lift AdmitsFusion (fun M N ⟨e⟩ =>
    propext (M.admitsFusion_iff.trans ((and_congr e.rigid_iff e.simpleUnit_iff).trans
      N.admitsFusion_iff.symm)))

end LinearMonoidal

variable [IsAlgClosed k]
namespace AlgebraObject
variable (A : AlgebraObject k)

/-- Connected means that the 1-cell `Vect ⟶ A` is simple. -/
def Connected : Prop := Simple A.algebra.unit

/-- Evaluation at the line detects simplicity of the unit 1-cell. -/
theorem connected_iff_simpleUnit :
    A.Connected ↔ Simple (𝟙_ A.toMonoidal.base.carrier) :=
  (simple_obj_iff (lineEquivalence A.base).functor A.algebra.unit).symm

/-- With duals on the product, connectivity is equivalent to fusion. -/
theorem connected_iff_fusion [RigidCategory A.toMonoidal.base.carrier] :
    A.Connected ↔ IsFusionCategory k A.toMonoidal.base.carrier :=
  A.connected_iff_simpleUnit.trans A.toMonoidal.simpleUnit_iff_fusion

/-- Connectivity is invariant under strong algebra equivalence. -/
theorem Comparison.connected_iff {A B : AlgebraObject k} (e : Comparison A B) :
    A.Connected ↔ B.Connected :=
  A.connected_iff_simpleUnit.trans (e.restrict.simpleUnit_iff.trans
    B.connected_iff_simpleUnit.symm)

/-- Invariant of the class of the algebra. -/
def connectedClass : Quotient (setoid (k := k)) → Prop :=
  Quotient.lift Connected (fun _ _ ⟨e⟩ => propext e.connected_iff)

/-- A multifusion category gives a connected algebra exactly when it is
fusion with the original tensor and duals. -/
theorem ofMultifusion_connected_iff (k : Type u) [Field k] [IsAlgClosed k]
    (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C] :
    (ofMultifusion k C).Connected ↔ IsFusionCategory k C := by
  let M := LinearMonoidal.ofMultifusion k C
  let : RigidCategory M.base.carrier := inferInstanceAs (RigidCategory C)
  exact M.toAlgebra.connected_iff_simpleUnit.trans
    (M.roundTrip.simpleUnit_iff.trans M.simpleUnit_iff_fusion)

end AlgebraObject

/-- Connected algebra classes with duals on the product correspond to
linear monoidal equivalence classes of fusion categories. -/
def connectedRigidAlgebraClassEquiv (k : Type u) [Field k] [IsAlgClosed k] :
    {q // AlgebraObject.rigidClass (k := k) q ∧ AlgebraObject.connectedClass q} ≃
      {q // LinearMonoidal.fusionClass (k := k) q} :=
  (algebraClassEquiv k).subtypeEquiv (Quotient.ind fun A =>
    (and_congr Iff.rfl A.connected_iff_simpleUnit).trans A.toMonoidal.admitsFusion_iff.symm)

end CatLib.TwoCategory.TwoVect
