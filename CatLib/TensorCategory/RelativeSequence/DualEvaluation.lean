/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:21:44 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TranslationEmbedding
public import CatLib.TensorCategory.RelativeSequence.DualRealization

/-! # Evaluation and detection of tensor functors between dual models -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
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
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (d : DualModel k C M D)
/-- The evaluation action, including its behavior on morphisms. -/
@[instance_reducible] def evalAction : MonoidalLeftAction D M := by
  let := d.monoidal
  exact RestrictAction.action d.equiv.functor M

variable [FiniteAbelianCategory k M] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem evalLinear (ex : IsExactModuleAction C M) :
    letI := d.evalAction
    LinearModuleCategory D M k := by
  let := d.monoidal
  let := d.linear
  let := d.additive
  let := finiteMultitensorOfExact k ex
  let := DualModuleCategory.linearModuleCategory k ex
  exact RestrictAction.linear d.equiv.functor (M := M) k

theorem evalTransitive (t : TransitiveAction C M) :
    letI := d.evalAction
    TransitiveAction D M := by
  let := d.evalAction
  exact d.transitive (ModuleWeight.exact k t) (fun _ _ => ⟨Iso.refl _⟩)

variable {B E N : Type*} [Category.{v} B] [Category.{v} E] [Category.{v} N]
    [FiniteTensorCategory k B] [FiniteTensorCategory k E]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k] (b : DualModel k B N E)

include d b in
/-- A strong monoidal functor between the models is tensor as soon as
evaluation at one nonzero image intertwines it with an exact inclusion. -/
theorem tensor_of_intertwiner (tc : TransitiveAction C M) (tb : TransitiveAction B N)
    (I : M ⥤ N) [I.Linear k] [PreservesFiniteColimits I]
    (m : M) (hn : ¬ IsZero (I.obj m)) (j : D ⥤ E) [j.Monoidal]
    (u : letI := d.evalAction
         letI := b.evalAction
         j ⋙ actionRight E (I.obj m) ≅ actionRight D m ⋙ I) :
    ∃ _ : j.Additive, IsTensorFunctor k j := by
  let := d.evalAction
  let := b.evalAction
  let := d.evalLinear (ModuleWeight.exact k tc)
  let := b.evalLinear (ModuleWeight.exact k tb)
  let := RingCategory.simpleUnit (C := E) k
  let F := actionRight E (I.obj m)
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : F.Faithful := faithful_of_detects_zero F (actionRight_detects_zero (C := E) _ hn)
  exact tensor_of_exact_evaluation (k := k) j F (actionRight D m ⋙ I) u

end CatLib.RelativeSequence.DualModel
