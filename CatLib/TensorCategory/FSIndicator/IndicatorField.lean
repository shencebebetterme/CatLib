/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TensorPower
public import CatLib.TensorCategory.Center.Semisimple.Induction.Modular
public import CatLib.TensorCategory.Center.Semisimple.Induction.SlideTrace
public import CatLib.TensorCategory.Center.Semisimple.SquaredDimension
public import CatLib.TensorCategory.FSIndicator.RotationTrace
public import CatLib.Modular.GaussOrder
public import CatLib.Modular.Integrality
public import CatLib.TensorCategory.Ribbon.Balanced.PartialTrace
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section
open CatLib.TensorCategory (globalDim)
attribute [local instance] CatLib.FusionCenter.centerRigid
attribute [local instance] CatLib.AdmitsFusion.ofExisting
open CatLib
/-! # Indicators in the cyclotomic field of the exponent -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory.FSRotation

universe w v u

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalStructure C] [TraceSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (Center C)]

omit [IsAlgClosed k] [TraceSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (Center C)] [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalStructure C] [Linear k C] [MonoidalLinear k C] in
/-- The inverse of the shift is the shift with the two lengths exchanged. -/
theorem shiftIso_inv_eq (V : C) (m l : ℕ) : (shiftIso V m l).inv = (shiftIso V l m).hom := by
  rw [← cancel_epi (shiftIso V m l).hom, Iso.hom_inv_id, shiftIso_eq V m l rfl,
    shiftIso_eq V l m (c := m + l) (Nat.add_comm l m)]
  simp

omit [TraceSpherical C] [IsFusionCategory k C] [IsFusionCategory k (Center C)]
  [IsAlgClosed k] in
/-- The trace of a rotation depends only on the isomorphism class of the object of the centre. -/
theorem trace_rotationPow_congr {X Y : Center C} (e : X ≅ Y) (V : C) (n : ℕ) (l : ℤ) :
    LinearMap.trace k _ (rotationPow k X V n l) = LinearMap.trace k _ (rotationPow k Y V n l) := by
  have hi : e.inv.f ≫ e.hom.f = 𝟙 Y.1 := congrArg (fun f => f.f) e.inv_hom_id
  have hi' : e.hom.f ≫ e.inv.f = 𝟙 X.1 := congrArg (fun f => f.f) e.hom_inv_id
  let E : (Y.1 ⟶ tensorPowerObject V n) ≃ₗ[k] (X.1 ⟶ tensorPowerObject V n) :=
    LinearEquiv.ofLinearMap (Linear.leftComp k _ e.hom.f) (Linear.leftComp k _ e.inv.f)
      (LinearMap.ext fun f => by simp [← Category.assoc, hi'])
      (LinearMap.ext fun f => by simp [← Category.assoc, hi])
  rw [← LinearMap.trace_conj' (rotationPow k Y V n l) E]
  congr 1
  refine LinearMap.ext fun f => ?_
  rw [LinearEquiv.conj_apply_apply]
  obtain ⟨g, rfl⟩ := E.surjective f
  rw [LinearEquiv.symm_apply_apply]
  exact rotationPow_naturality k e.hom V n l g

/-- The double braidings exchange the rotations by `(m, -l)` and `(l, m)`. -/
theorem sum_trace_rotationPow_mul_hopfLinkScalar [Finite (SimpleClass (Center C))]
    (V : C) (m l : ℕ) (Y : SimpleClass (Center C)) :
    ∑ W : SimpleClass (Center C),
        LinearMap.trace k _ (rotationPow k W.rep V m (-(l : ℤ))) *
          hopfLinkScalar k W.rep Y.rep =
      globalDim k C * LinearMap.trace k _
        (rotationPow k (SimpleClass.dual k Y).rep V l (m : ℤ)) := by
  have hb : ∀ W : Center C, rotationPow k W V m (-(l : ℤ)) =
      Center.blockBackward k W (shiftIso V m l).inv := fun W => by
    rw [← rotateBackward_pow_eq_blockBackward]
    rcases l with _ | l
    · exact (pow_zero (rotateForward k W V m)).trans (pow_zero _).symm
    · rfl
  have h := Center.sum_hopfLinkScalar_mul_trace_blockBackward (k := k) Y.rep
    (shiftIso V m l).inv
  rw [shiftIso_inv_eq V m l, ← rotateForward_pow_eq_blockForward] at h
  obtain ⟨e⟩ := (SimpleClass.dual_eq_iff k Y (SimpleClass.dual k Y)).1 rfl
  rw [← trace_rotationPow_congr e]
  refine Eq.trans (Finset.sum_congr rfl fun W _ => ?_) h
  rw [hb, shiftIso_inv_eq, mul_comm]

end General

end CatLib.FusionCategory.FSRotation
