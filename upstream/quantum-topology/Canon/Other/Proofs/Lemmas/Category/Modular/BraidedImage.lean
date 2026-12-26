/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
public import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
public import Canon.Other.Proofs.Lemmas.Category.Modular.PositiveDimensions
public import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
public import Canon.Other.Proofs.Lemmas.Category.Sliding
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Braided functors between categories with positive dimensions -/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ u₁ u₂

section Multiplicity

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [IsSemisimpleCategory C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [∀ X : D, IsArtinianObject X]
  [∀ X : D, IsNoetherianObject X] [∀ X : C, IsArtinianObject X]
  [∀ X : C, IsNoetherianObject X] [Finite (SimpleClass C)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

omit [Field k] [IsAlgClosed k] [Finite (SimpleClass C)] in
/-- The multiplicities of the image of an object under an additive functor out of a semisimple
category are the sums of those of the images of its simple summands. -/
theorem multiplicity_map [Fintype (SimpleClass C)] (F : C ⥤ D) [F.Additive] (X : C)
    (t : SimpleClass D) :
    multiplicity k (F.obj X) t =
      ∑ s : SimpleClass C, multiplicity k X s * multiplicity k (F.obj s.rep) t := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
  rw [multiplicity_congr k (F.mapIso e ≪≫ F.mapBiproduct f), multiplicity_biproduct,
    ← Finset.sum_fiberwise Finset.univ (fun i => SimpleClass.mk (f i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [multiplicity_eq_card k e, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.1 hi).2, multiplicity_congr k (F.mapIso (SimpleClass.rep_mk (f i)).some)]
  rfl

end Multiplicity

end Canon
