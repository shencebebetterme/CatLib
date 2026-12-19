/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:56:04 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TranslationEvaluation

/-! # Classes of exact sequences with a fixed identification on the kernel -/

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

variable (A) in
/-- An extension with a specified identification on the kernel module.
The unit slice lineator records the identification as a module functor. -/
structure Extension where
  middle : Type (v+1)
  [category : Category.{v} middle]
  [tensor : FiniteTensorCategory k middle]
  inclusion : A ⥤ middle
  [incMonoidal : inclusion.Monoidal]
  [incAdditive : inclusion.Additive]
  [incTensor : IsTensorFunctor k inclusion]
  [incFull : inclusion.Full]
  quotient : letI := rightAction T; middle ⥤ DualModuleCategory Cᴹᵒᵖ N k
  [monoidal : quotient.Monoidal]
  linear : letI := rightAction T; letI := additive T; letI := ExteriorRight.linear T
           quotient.Linear k
  [rex : PreservesFiniteColimits quotient]
  dominant : IsDominant quotient
  marking : letI := rightAction T
            letI := RestrictAction.action quotient N
            letI := RestrictAction.action inclusion N
            (slice T).LeftLinear A
  exact : letI := rightAction T
          letI := additive T
          letI := ExteriorRight.linear T
          letI := linear
          letI := RestrictAction.action quotient N
          letI := RestrictAction.linear_of_endofunctors quotient
          IsExact inclusion T

attribute [instance] Extension.category Extension.tensor Extension.incMonoidal Extension.incAdditive
  Extension.incTensor Extension.incFull Extension.monoidal Extension.rex

variable {T}

/-- The chosen comparison between the restricted action and the fixed
action of the kernel on M. -/
def Extension.constraint (X : Extension A T) (a : A) (m : M) :
    letI := rightAction T
    (X.quotient.obj (X.inclusion.obj a)).unmop.obj.toFunctor.obj ((slice T).obj m) ≅
      (slice T).obj (a ⊙ₗ m) := by
  letI := rightAction T
  letI := RestrictAction.action X.quotient N
  letI := RestrictAction.action X.inclusion N
  letI := X.marking
  exact μₗIso (slice T) a m


/-- The two monoidal comparisons have to induce the given comparison
on M. Restricting the square to the unit slice expresses this condition. -/
def Extension.Equivalent (X Y : Extension A T) : Prop :=
  letI := rightAction T
  ∃ (H : X.middle ⥤ Y.middle) (_ : H.Monoidal) (_ : H.Linear k) (_ : H.IsEquivalence)
    (i : X.inclusion ⋙ H ≅ Y.inclusion) (q : X.quotient ≅ H ⋙ Y.quotient),
    i.hom.IsMonoidal ∧ q.hom.IsMonoidal ∧
    ∀ a m, (q.hom.app (X.inclusion.obj a)).unmop.hom.hom.app ((slice T).obj m) ≫
      (Y.quotient.map (i.hom.app a)).unmop.hom.hom.app ((slice T).obj m) ≫
        (Y.constraint a m).hom = (X.constraint a m).hom

variable (A T) in
/-- Extension classes for fixed ends and module action in the indicated
Deligne model of C ⊠ M. -/
abbrev ExtensionClasses := Quot (Extension.Equivalent (A := A) (T := T))

end CatLib.RelativeSequence
