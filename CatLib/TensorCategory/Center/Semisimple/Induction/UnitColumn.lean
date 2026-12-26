/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Algebra.Basic
public import CatLib.TensorCategory.Sliding
public import CatLib.Modular.PositiveDimensions
public import CatLib.Modular.Integrality
public import CatLib.Modular.Balancing
public import CatLib.TensorCategory.FSIndicator.IndicatorField
public import CatLib.Modular.CharacterSymmetry

@[expose] public section
open CatLib.TensorCategory (globalDim)
attribute [local instance] CatLib.FusionCenter.centerRigid
attribute [local instance] CatLib.AdmitsFusion.ofExisting
open CatLib
/-!
# The multiplicities of the unit as a column of the double braidings of the centre

For a spherical fusion category the multiplicities of the unit in the underlying objects of the
simple objects of the centre are an eigenvector of the matrix of the double braidings, with the
dimension of the category as eigenvalue.
-/

open CategoryTheory MonoidalCategory Module

namespace CatLib.FusionCategory.Center
open CategoryTheory.Center

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The morphisms to the unit are as many as the multiplicity of the unit class. -/
theorem finrank_hom_unit_eq_multiplicity (A : C) :
    finrank k (A ⟶ 𝟙_ C) = LocallyFinite.multiplicity k A (SimpleClass.unit C k) := by
  have := IsMultifusionCategory.schur k (C := C)
  rw [IsMultifusionCategory.multiplicity_eq_finrank_hom, GrothendieckRing.finrank_hom_comm k A]
  exact (Linear.homCongr k (nonempty_unitClass_iso (k := k)).some.symm (Iso.refl A)).finrank_eq

variable [PivotalStructure C] [TraceSpherical C] [IsFusionCategory k (Center C)]

/-- The double braidings with a simple object of the centre, weighted by the multiplicities of the
unit, sum to the dimension of the category times the multiplicity of the unit in it. -/
theorem sum_multiplicity_unit_mul_hopfLinkScalar [Finite (SimpleClass (Center C))]
    (Y : SimpleClass (Center C)) :
    ∑ W : SimpleClass (Center C),
        (LocallyFinite.multiplicity k W.rep.1 (SimpleClass.unit C k) : k) * hopfLinkScalar k W.rep Y.rep =
      globalDim k C * LocallyFinite.multiplicity k Y.rep.1 (SimpleClass.unit C k) := by
  have htr : ∀ W : Center C, LinearMap.trace k _ (rotationPow k W (𝟙_ C) 0 (0 : ℤ)) =
      (LocallyFinite.multiplicity k W.1 (SimpleClass.unit C k) : k) := fun W => by
    change LinearMap.trace k (W.1 ⟶ 𝟙_ C) 1 = _
    rw [LinearMap.trace_one, finrank_hom_unit_eq_multiplicity]
  have h := FSRotation.sum_trace_rotationPow_mul_hopfLinkScalar (k := k) (𝟙_ C) 0 0 Y
  simp only [Nat.cast_zero, neg_zero, htr] at h
  rw [h]
  obtain ⟨a⟩ := (SimpleClass.dual_eq_iff k Y _).1 rfl
  have := IsMultifusionCategory.schur k (C := C)
  let a' : (SimpleClass.dual k Y).rep.1 ≅ (Y.rep.1ᘁ : C) := (Center.forget C).mapIso a.symm
  rw [LocallyFinite.multiplicity_congr k a',
    GrothendieckRing.multiplicity_of_exactPairing k Y.rep.1, SimpleClass.dual_unit]

omit [PivotalStructure C] [TraceSpherical C] [IsAlgClosed k] in
/-- The multiplicities in the underlying object are those in the simple classes of the centre,
counted with their multiplicities. -/
theorem multiplicity_fst_eq_sum [Fintype (SimpleClass (Center C))] (A : Center C)
    (s : SimpleClass C) :
    LocallyFinite.multiplicity k A.1 s = ∑ z : SimpleClass (Center C),
      LocallyFinite.multiplicity k A z * LocallyFinite.multiplicity k z.rep.1 s := by
  have := IsMultifusionCategory.schur k (C := C)
  have := IsMultifusionCategory.schur k (C := Center C)
  have : (Center.forget C).Additive := ⟨fun {_ _ _ _} => rfl⟩
  exact (IsMultifusionCategory.semisimple (k := k) A).multiplicity_map k (Center.forget C) s

end CatLib.FusionCategory.Center
