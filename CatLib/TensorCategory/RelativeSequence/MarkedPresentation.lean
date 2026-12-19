/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:14:57 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Classes
public import CatLib.TensorCategory.RelativeSequence.FromKernel

/-! # Marked extensions and the original functor conditions -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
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
variable {k : Type v} [Field k] [IsAlgClosed k] {A C M : Type*} {B N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

open ExteriorRight MonoidalOpposite

/-- Regard a sequence in Definition 3.1(ii) as a marked extension,
using the action of the kernel itself on the unit slice. Both tensor
functors and the middle category are unchanged. -/
def Extension.ofSequence (nz : ∃ m : M, ¬ IsZero m) :
    letI := rightAction T
    letI := additive T
    letI := ExteriorRight.linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    ∀ (ker : ∀ X, i.essImage X ↔ kernel B T X),
    letI := kernelAction i T ker
    letI := kernelLinear i T ker
    IsExactModuleAction A M → IsIndecomposableModuleCategory k A M →
    IsDominant F → (∀ X : B, NormalAt T X) → Extension A T := by
  letI := rightAction T
  letI := additive T
  letI := ExteriorRight.linear T
  intro F _ _ _
  letI := RestrictAction.action F N
  letI := RestrictAction.linear_of_endofunctors F
  intro ker
  letI := kernelAction i T ker
  letI := kernelLinear i T ker
  intro ex ind dom nor
  exact {
    middle := B
    inclusion := i
    quotient := F
    linear := inferInstance
    dominant := dom
    marking := kernelSlice i T ker
    exact := (of_kernel i T nz F ker ex ind dom nor).1 }

variable {T} [MonoidalLeftAction A M] (X : Extension A T)

/-- Recover the three functor conditions, including the largest quotient
form of normality, from an arbitrary marked extension. -/
theorem Extension.conditions :
    letI := rightAction T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    IsDominant X.quotient ∧ (∀ Y, X.inclusion.essImage Y ↔ kernel X.middle T Y) ∧
      ∀ Y : X.middle, NormalAt T Y := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  exact ⟨X.dominant,X.exact.2.2,normal_iff_largest.mp X.exact.2.1⟩

end CatLib.RelativeSequence
