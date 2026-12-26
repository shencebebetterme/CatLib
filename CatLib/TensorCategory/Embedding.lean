/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.SimpleClassFunctor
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
public import CatLib.FusionRing.FusionSupport
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Order.Compact

@[expose] public section
attribute [local instance] CatLib.AdmitsFusion.ofExisting
open CatLib
/-!
# Fully faithful monoidal functors between fusion categories

A fully faithful linear monoidal functor between fusion categories carries simple objects to
simple objects, injectively on classes, and preserves multiplicities.
-/

open CategoryTheory MonoidalCategory Module

namespace CatLib.FusionCategory

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [IsFusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- Summing over the multiplicities of an image is summing over those of the object. -/
theorem sum_multiplicity_obj [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] {R : Type*}
    [CommSemiring R] (A : C) (g : SimpleClass D → R) :
    ∑ t, (LocallyFinite.multiplicity k (F.obj A) t : R) * g t =
      ∑ s, (LocallyFinite.multiplicity k A s : R) * g (SimpleClass.mapOfFull k F s) := by
  classical
  have := IsMultifusionCategory.schur k (C := C)
  have := IsMultifusionCategory.schur k (C := D)
  simp only [(IsMultifusionCategory.semisimple (k := k) A).multiplicity_map k F, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := SimpleClass.simple_obj_of_full k F s.rep
  simp only [LocallyFinite.multiplicity_simple]
  rw [Finset.sum_eq_single (SimpleClass.mapOfFull k F s)]
  · simp [SimpleClass.mapOfFull, SimpleClass.map]
  · intro t _ ht
    rw [if_neg fun h => ht h.symm]
    simp
  · simp

/-- A constituent of an image is the image of a class. -/
theorem exists_eq_simpleImage {A : C} {t : SimpleClass D}
    (h : LocallyFinite.multiplicity k (F.obj A) t ≠ 0) :
    ∃ s, t = SimpleClass.mapOfFull k F s ∧ LocallyFinite.multiplicity k A s ≠ 0 := by
  classical
  have := FiniteAbelianCategory.finite_simples (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := FiniteAbelianCategory.finite_simples (C := D) k
  let := Fintype.ofFinite (SimpleClass D)
  have hsum := sum_multiplicity_obj (k := k) F (R := ℕ) A fun t' => if t' = t then 1 else 0
  simp only [Nat.cast_id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hsum
  rw [hsum] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rcases eq_or_ne (SimpleClass.mapOfFull k F s) t with heq | hne
  · rw [if_pos heq] at hs
    exact ⟨s, heq.symm, hs⟩
  · exact absurd (if_neg hne) hs

end CatLib.FusionCategory
