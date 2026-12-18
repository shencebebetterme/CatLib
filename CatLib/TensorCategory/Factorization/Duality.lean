/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:52:09 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Orbit
public import CatLib.TensorCategory.RelativeSequence.Duality

/-! # Duality between finite factorizations and relative extensions -/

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
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {j : D ⥤ E} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    {S : DeligneTensorProduct.{v,max (v+1) l} k Q C U}
open MonoidalOpposite
attribute [local instance] regularLinearModuleCategory

/-- Basak–Gelaki 5.1(1), in the dual models of Etingof–Gelaki (8).
The factors are the regular dual of C and the dual of A on M. -/
theorem finite_dual_factorization [i.Full] (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (m : ∃ x : M, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (ev : ∀ x : C, Nonempty (actionRight D x ≅ c.equiv.functor ⋙
      (unmopEquiv _).functor ⋙ (rightExactModuleFunctor C C C k).ι ⋙
        ModuleFunctor.forget ⋙ (evaluation C C).obj x))
    (emb : EmbeddingModel j S c.equiv) (res : RestrictionModel i T S b.equiv)
    (e' : Extends j S) (lin : letI := RestrictAction.action j U; (slice S).LeftLinear D)
    (r : Translations E S) :
    j.Full ∧ ∃ (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q)
      (_ : q.Full), FiniteFactorization.Exact (k := k) j q := by
  let := RingCategory.simpleUnit (C := C) k
  have nz : ∃ x : C, ¬ IsZero x := ⟨𝟙_ C,Simple.not_isZero _⟩
  have bc : BaseChange B T T := by
    intro Y
    obtain ⟨R,_,_,col,comm,t⟩ := e.translate Y
    exact ⟨R,col,comm,t⟩
  obtain ⟨full,ex,ind,seq⟩ := dual_exact h e ta (FiniteFactorization.regular_transitive k)
    m nz a b c bc (fun X x => ⟨(ev x).some.app X⟩) emb res e' lin
  let u : actionRight D (𝟙_ C) ≅ c.equiv.functor ⋙ (unmopEquiv _).functor ⋙
      (RightExactModuleFunctor.regularEquivalence k C C).functor := (ev _).some
  let := Functor.isEquivalence_of_iso u.symm
  exact ⟨full,regular_factors (𝟙_ C) seq e' lin (ind.transitive k ex) r⟩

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
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {t : D ⥤ E} [t.Additive] [t.Monoidal] [IsTensorFunctor k t]
    {V : DeligneTensorProduct.{u,u+1} k L A W}
    {P : DeligneTensorProduct.{u,u+1} k Q L U}

/-- Basak–Gelaki 5.1(2). Dualize the regular extension with respect to any
nonzero exact indecomposable module over the second factor. -/
theorem dual_extension (h : Exact (k := k) i j)
    (ex : IsExactModuleAction C L) (ind : IsIndecomposableModuleCategory k C L)
    (l : ∃ x : L, ¬ IsZero x)
    (a : DualModel k A A Q) (b : DualModel k B W E)
    (c : DualModel k C L D) (change : BaseChange B h.product V)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (emb : EmbeddingModel t P c.equiv) (res : RestrictionModel i V P b.equiv)
    (e : Extends t P)
    (lin : letI := RestrictAction.action t U; (slice P).LeftLinear D) :
    t.Full ∧ IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      IsExact t P := by
  let := RingCategory.simpleUnit (C := A) k
  exact dual_exact h.regular_exact h.extends_action (regular_transitive k) (ind.transitive k ex)
    ⟨𝟙_ A,Simple.not_isZero _⟩ l a b c change ev emb res e lin

end FiniteFactorization
end CatLib
