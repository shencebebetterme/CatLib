/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:57:53 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Classes

/-! # Passing between exact tensor quotients and marked representatives -/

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
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    (T : DeligneTensorProduct.{v,v+1} k C M N)
variable [IsAlgClosed k] {B : Type (v+1)} [Category.{v} B] [FiniteTensorCategory k B]
    [act : MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]

/-- Make an extension representative with both arrows and the slice marking. -/
def representative (h : IsExact i T) (p : ExteriorRight.HasQuotient T i) : Extension A T := by
  letI := rightAction T
  letI := additive T
  letI := ExteriorRight.linear T
  let F := p.choose
  letI := p.choose_spec.choose
  letI := p.choose_spec.choose_spec.choose
  letI := p.choose_spec.choose_spec.choose_spec.choose
  letI := p.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have q := p.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine {
    middle := B, inclusion := i, quotient := F, linear := inferInstance,
    dominant := q.2.1, marking := q.2.2.2.2.some, exact := ?_ }
  have e : RestrictAction.action F N = act := q.1
  suffices ∀ s : MonoidalLeftAction B N, s = act →
      letI := s
      ∀ _ : LinearModuleCategory B N k, IsExact i T from
    this _ e (RestrictAction.linear_of_endofunctors F)
  rintro _ rfl _
  exact h

variable {T}

/-- Recover the action-based quotient predicate with the original marking. -/
theorem Extension.hasQuotient (X : Extension A T) :
    letI := rightAction T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    ExteriorRight.HasQuotient T X.inclusion := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  exact ⟨X.quotient,inferInstance,X.linear,exact_of_monoidal T X.quotient,inferInstance,
    rfl,X.dominant,normal_iff_largest.mp X.exact.2.1,X.exact.2.2,⟨X.marking⟩⟩

end CatLib.RelativeSequence
