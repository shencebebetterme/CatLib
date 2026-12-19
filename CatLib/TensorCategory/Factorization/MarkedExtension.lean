/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:51:30 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MarkedDuality
public import CatLib.TensorCategory.Factorization.RegularFunctor

/-! # Reverse duality with the specified kernel module -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A C : Type*} {B : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
open RelativeSequence MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] regularLinearModuleCategory

open RelativeSequence.ExteriorRight
variable {L : Type (v+1)} [Category.{v} L] [Abelian L] [Linear k L]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k] [FiniteAbelianCategory k L]
    {D Q : Type*} [Category.{v} D] [Category.{v} Q]
    [FiniteTensorCategory k D] [FiniteTensorCategory k Q]
    (a : DualModel k A A Q) (c : DualModel k C L D)

include a in
/-- Dualizing the regular extension produces an exact tensor quotient
with the specified D-action on L and a D-linear unit slice. -/
theorem Exact.marked_extension (h : Exact (k := k) i j)
    (l0 : ∃ l : L, ¬ IsZero l) (el : IsExactModuleAction C L)
    (il : IsIndecomposableModuleCategory k C L) :
    letI := c.evalAction
    ∃ (W : Type (v+1)) (_ : Category.{v} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction B W) (_ : LinearModuleCategory B W k)
      (V : DeligneTensorProduct.{v,v+1} k L A W)
      (E : Type (v+1)) (_ : Category.{v} E) (_ : FiniteTensorCategory k E)
      (b : DualModel k B W E)
      (U : Type (v+1)) (_ : Category.{v} U) (_ : Abelian U) (_ : Linear k U)
      (_ : FiniteAbelianCategory k U) (S : DeligneTensorProduct.{v,v+1} k Q L U)
      (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full),
      TransitiveAction B W ∧ BaseChange B h.product V ∧ RestrictionModel i V S b.equiv ∧
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      Extends j S ∧ IsExact j S ∧ HasQuotient S j := by
  let := RingCategory.simpleUnit (C := A) k
  have t := regular_transitive (D := A) k
  exact dual_of_quotient i h.product a c ⟨𝟙_ A,Simple.not_isZero _⟩ l0
    (ModuleWeight.exact k t) (t.indecomposable k) el il h.regular_exact h.regular_quotient

end CatLib.FiniteFactorization
