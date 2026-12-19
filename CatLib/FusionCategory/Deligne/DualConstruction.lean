/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:59:26 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ExtensionDuality
public import CatLib.TensorCategory.RelativeSequence.DualTranslations

/-! # Constructing the dual action for fusion factorizations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FusionCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FusionCategory k D] [FusionCategory k E] [FusionCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D C] [LinearModuleCategory D C k]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q C U)
open MonoidalOpposite ClosedSimpleClasses
attribute [local instance] regularLinearModuleCategory

/-- Gelaki 4.1(i), in the dual models of Etingof–Gelaki (8).
The factors are the regular dual of C and the dual of A on M. -/
theorem dual_factorization_action [i.Full] (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (m : ∃ x : M, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (ev : ∀ x : C, Nonempty (actionRight D x ≅ c.equiv.functor ⋙
      (unmopEquiv _).functor ⋙ (rightExactModuleFunctor C C C k).ι ⋙
        ModuleFunctor.forget ⋙ (evaluation C C).obj x))
    (act : letI := RestrictAction.action i N; MixedRankOne.ExteriorAction A T) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      Translations E S ∧
      ∀ (j : D ⥤ E) [j.Additive] [j.Monoidal] [IsTensorFunctor k j],
        EmbeddingModel j S c.equiv →
        (letI := RestrictAction.action j U; (slice S).LeftLinear D) →
        ∃ (ffj : j.FullyFaithful) (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : q.Linear k)
          (ff : q.FullyFaithful), (FusionImage.classes k j ffj).ExactFactorization
            (FusionImage.classes k q ff) := by
  obtain ⟨act',lin,res,r⟩ := dualTranslations i b T S a (ModuleWeight.exact k ta)
    (ModuleWeight.exact k (e.transitive h.1 ta)) act
  refine ⟨act',lin,r,?_⟩
  intro j _ _ _ emb sl
  have ext : Extends j S := ⟨fun X x => ⟨lineator j S sl X x⟩,r.translate S⟩
  exact dual_factorization h e ta m a b c ev emb res ext sl r

end RelativeSequence
end CatLib

open CategoryTheory MonoidalCategory Limits
namespace CatLib.ClosedSimpleClasses.ExactFactorization
open RelativeSequence MonoidalOpposite
open scoped MonoidalLeftAction
attribute [local instance] regularLinearModuleCategory inclusion
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}
variable {L W D E Q U : Type*}
    [CategoryTheory.Category.{u} L] [CategoryTheory.Category.{u} W]
    [CategoryTheory.Category.{u} D] [CategoryTheory.Category.{u} E]
    [CategoryTheory.Category.{u} Q] [CategoryTheory.Category.{u} U]
    [FusionCategory k D] [FiniteTensorCategory k E] [FusionCategory k Q]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction T.Category L] [LinearModuleCategory T.Category L k]
    [MonoidalLeftAction C W] [LinearModuleCategory C W k]
    [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    {V : DeligneTensorProduct.{u,u+1} k L S.Category W}
    (P : DeligneTensorProduct.{u,u+1} k Q L U)

/-- Gelaki 4.1(ii). Dualize the regular extension with respect to any
nonzero exact indecomposable module over the second factor. -/
theorem dual_extension_action (h : S.ExactFactorization T)
    (ex : IsExactModuleAction T.Category L) (ind : IsIndecomposableModuleCategory k T.Category L)
    (l : ∃ x : L, ¬ IsZero x)
    (a : DualModel k S.Category S.Category Q) (b : DualModel k C W E)
    (c : DualModel k T.Category L D) (change : BaseChange C h.product V)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (act : letI := RestrictAction.action S.property.ι W; MixedRankOne.ExteriorAction S.Category V) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      Translations E P ∧
      ∀ (j : D ⥤ E) [j.Additive] [j.Monoidal] [IsTensorFunctor k j],
        EmbeddingModel j P c.equiv →
        (letI := RestrictAction.action j U; (slice P).LeftLinear D) →
        j.Full ∧ IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
          IsExact j P ∧ IsFusionCategory k E := by
  have ta := regular_transitive (D := S.Category) k
  have tw := change.transitive h.regular_exact.1 ta (ind.transitive k ex)
  obtain ⟨act',lin,res,r⟩ := dualTranslations S.property.ι b V P a (ModuleWeight.exact k ta)
    (ModuleWeight.exact k tw) act
  refine ⟨act',lin,r,?_⟩
  intro j _ _ _ emb sl
  have ext : Extends j P := ⟨fun X x => ⟨lineator j P sl X x⟩,r.translate P⟩
  exact dual_extension h ex ind l a b c change ev emb res ext sl

end CatLib.ClosedSimpleClasses.ExactFactorization
