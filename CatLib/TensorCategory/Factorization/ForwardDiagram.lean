/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:22:16 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.MarkedFactors
public import CatLib.TensorCategory.RelativeSequence.Classes
public import CatLib.TensorCategory.Factorization.Classes
public import CatLib.TensorCategory.RelativeSequence.DualEvaluation
public import CatLib.TensorCategory.RelativeSequence.DualRealization

/-! # The two distinguished embeddings in the forward factorization -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.Extension
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q D : Type*} [Category.{v} Q] [Category.{v} D]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    (a : DualModel k A M Q) (c : DualModel k C C D)
    (X : Extension A T)

open FiniteFactorization
set_option quotPrecheck false
local notation "I" => markedSlice (i := X.inclusion) (T := T) X.marking
local notation "R" => ExtensionLift.orbit X.inclusion (I)
local notation "L" => ExtensionLift.lift X.inclusion (I)
local notation "V" => ModuleFunctor.regularDualEquivalence k C
local notation "Z₀" => c.equiv.functor ⋙ (V).inverse ⋙ doubleDualAction k Cᴹᵒᵖ N

/-- The forward factorization, allowing an arbitrary small model of the
middle dual. Both arrows are compared as monoidal functors. -/
def IsForward (Z : Diagram k D Q) : Prop :=
  letI := rightAction T
  letI := additive T
  letI := ExteriorRight.linear T
  letI := X.linear
  letI := RestrictAction.action X.quotient N
  letI := RestrictAction.linear_of_endofunctors X.quotient
  letI := a.monoidal
  letI := c.monoidal
  letI : (V).inverse.Monoidal := (V).inverseMonoidal
  ∃ (b : DualModel k X.middle N Z.middle) (r : (R).IsEquivalence),
    letI := b.monoidal
    letI := r
    ∃ (s : Z.first ⋙ b.equiv.functor ≅ a.equiv.functor ⋙ (L))
      (t : Z.second ⋙ b.equiv.functor ≅ (Z₀) ⋙ dualTensorFunctor k X.quotient N),
      s.hom.IsMonoidal ∧ t.hom.IsMonoidal

variable [IsAlgClosed k]

theorem transitive (ta : TransitiveAction A M) :
    letI := rightAction T
    letI := RestrictAction.action X.quotient N
    TransitiveAction X.middle N := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  exact (canonical T X.inclusion X.quotient X.marking).2.extends_action.transitive X.exact.1 ta

include a c in
theorem slice_equivalence (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := rightAction T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    ∀ {E : Type (v+1)} [Category.{v} E] [FiniteTensorCategory k E]
      (_ : DualModel k X.middle N E), (R).IsEquivalence := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  intro E _ _ b
  let := c.evalAction
  let := c.evalLinear (ModuleWeight.exact k (FiniteFactorization.regular_transitive (D := C) k))
  obtain ⟨U,_,_,_,_,⟨S⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k Q C
  exact marked_orbit S X.exact ta nz a b c (fun _ _ => ⟨Iso.refl _⟩)
    (endTranslations X.quotient) X.marking (sliceIso T)

end CatLib.RelativeSequence.Extension
