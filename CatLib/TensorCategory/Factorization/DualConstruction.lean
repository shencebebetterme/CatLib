/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:59:26 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Duality
public import CatLib.TensorCategory.RelativeSequence.DualTranslations

/-! # Constructing the dual action for finite factorizations -/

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
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D C] [LinearModuleCategory D C k]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q C U)
open MonoidalOpposite
attribute [local instance] regularLinearModuleCategory

/-- Basak–Gelaki 5.1(1), in the dual models of Etingof–Gelaki (8).
The factors are the regular dual of C and the dual of A on M. -/
theorem finite_dual_factorization_action [i.Full] (h : IsExact i T) (e : Extends i T)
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
        j.Full ∧ ∃ (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q)
          (_ : q.Full), FiniteFactorization.Exact (k := k) j q := by
  obtain ⟨act',lin,res,r⟩ := dualTranslations i b T S a (ModuleWeight.exact k ta)
    (ModuleWeight.exact k (e.transitive h.1 ta)) act
  refine ⟨act',lin,r,?_⟩
  intro j _ _ _ emb sl
  have ext : Extends j S := ⟨fun X x => ⟨lineator j S sl X x⟩,r.translate S⟩
  exact finite_dual_factorization h e ta m a b c ev emb res ext sl r

end RelativeSequence
end CatLib

namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A C : Type*} {B : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
open RelativeSequence MonoidalOpposite
open scoped MonoidalLeftAction
attribute [local instance] regularLinearModuleCategory
variable {L W D E Q U : Type*}
    [CategoryTheory.Category.{u} L] [CategoryTheory.Category.{u} W]
    [CategoryTheory.Category.{u} D] [CategoryTheory.Category.{u} E]
    [CategoryTheory.Category.{u} Q] [CategoryTheory.Category.{u} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    {V : DeligneTensorProduct.{u,u+1} k L A W}
    (P : DeligneTensorProduct.{u,u+1} k Q L U)

/-- Basak–Gelaki 5.1(2). Dualize the regular extension with respect to any
nonzero exact indecomposable module over the second factor. -/
theorem dual_extension_action (h : Exact (k := k) i j)
    (ex : IsExactModuleAction C L) (ind : IsIndecomposableModuleCategory k C L)
    (l : ∃ x : L, ¬ IsZero x)
    (a : DualModel k A A Q) (b : DualModel k B W E)
    (c : DualModel k C L D) (change : BaseChange B h.product V)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (act : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      Translations E P ∧
      ∀ (t : D ⥤ E) [t.Additive] [t.Monoidal] [IsTensorFunctor k t],
        EmbeddingModel t P c.equiv →
        (letI := RestrictAction.action t U; (slice P).LeftLinear D) →
        t.Full ∧ IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
          IsExact t P := by
  have ta := regular_transitive (D := A) k
  have tw := change.transitive h.regular_exact.1 ta (ind.transitive k ex)
  obtain ⟨act',lin,res,r⟩ := dualTranslations i b V P a (ModuleWeight.exact k ta)
    (ModuleWeight.exact k tw) act
  refine ⟨act',lin,r,?_⟩
  intro t _ _ _ emb sl
  have ext : Extends t P := ⟨fun X x => ⟨lineator t P sl X x⟩,r.translate P⟩
  exact dual_extension h ex ind l a b c change ev emb res ext sl

end FiniteFactorization
end CatLib
