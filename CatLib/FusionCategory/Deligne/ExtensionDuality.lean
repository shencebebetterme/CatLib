/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:44:33 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.FactorExtension
public import CatLib.FusionCategory.Deligne.RegularFactorization
public import CatLib.TensorCategory.RelativeSequence.Duality
public import CatLib.TensorCategory.RelativeSequence.Semisimple

/-! # Exact factorizations and dual extensions -/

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
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {j : D ⥤ E} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    {S : DeligneTensorProduct.{v,max (v+1) l} k Q C U}
open MonoidalOpposite ClosedSimpleClasses
attribute [local instance] regularLinearModuleCategory

/-- Gelaki 4.1(i), in the dual models of Etingof–Gelaki (8).
The factors are the regular dual of C and the dual of A on M. -/
theorem dual_factorization [i.Full] (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (m : ∃ x : M, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (ev : ∀ x : C, Nonempty (actionRight D x ≅ c.equiv.functor ⋙
      (unmopEquiv _).functor ⋙ (rightExactModuleFunctor C C C k).ι ⋙
        ModuleFunctor.forget ⋙ (evaluation C C).obj x))
    (emb : EmbeddingModel j S c.equiv) (res : RestrictionModel i T S b.equiv)
    (e' : Extends j S) (lin : letI := RestrictAction.action j U; (slice S).LeftLinear D)
    (r : Translations E S) :
    ∃ (ffj : j.FullyFaithful) (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : q.Linear k)
      (ff : q.FullyFaithful), (FusionImage.classes k j ffj).ExactFactorization
        (FusionImage.classes k q ff) := by
  let := FusionCategory.simpleUnit (C := C) k
  have nz : ∃ x : C, ¬ IsZero x := ⟨𝟙_ C,Simple.not_isZero _⟩
  have bc : BaseChange B T T := by
    intro Y
    obtain ⟨R,_,_,col,comm,t⟩ := e.translate Y
    exact ⟨R,col,comm,t⟩
  obtain ⟨full,ex,ind,seq⟩ := dual_exact h e ta (ExactFactorization.regular_transitive k)
    m nz a b c bc (fun X x => ⟨(ev x).some.app X⟩) emb res e' lin
  let u : actionRight D (𝟙_ C) ≅ c.equiv.functor ⋙ (unmopEquiv _).functor ⋙
      (RightExactModuleFunctor.regularEquivalence k C C).functor := (ev _).some
  let := Functor.isEquivalence_of_iso u.symm
  exact ⟨Functor.FullyFaithful.ofFullyFaithful j,
    regular_factorization seq e' lin (ind.transitive k ex) (𝟙_ C) r⟩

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
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {j : D ⥤ E} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    {V : DeligneTensorProduct.{u,u+1} k L S.Category W}
    {P : DeligneTensorProduct.{u,u+1} k Q L U}

/-- Gelaki 4.1(ii). Dualize the regular extension with respect to any
nonzero exact indecomposable module over the second factor. -/
theorem dual_extension (h : S.ExactFactorization T)
    (ex : IsExactModuleAction T.Category L) (ind : IsIndecomposableModuleCategory k T.Category L)
    (l : ∃ x : L, ¬ IsZero x)
    (a : DualModel k S.Category S.Category Q) (b : DualModel k C W E)
    (c : DualModel k T.Category L D) (change : BaseChange C h.product V)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (emb : EmbeddingModel j P c.equiv) (res : RestrictionModel S.property.ι V P b.equiv)
    (e : Extends j P)
    (lin : letI := RestrictAction.action j U; (slice P).LeftLinear D) :
    j.Full ∧ IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      IsExact j P ∧ IsFusionCategory k E := by
  let := FusionCategory.simpleUnit (C := S.Category) k
  obtain ⟨fj,xd,idL,hj⟩ := dual_exact h.regular_exact h.extends_action (regular_transitive k) (ind.transitive k ex)
    ⟨𝟙_ S.Category,Simple.not_isZero _⟩ l a b c change ev emb res e lin
  exact ⟨fj,xd,idL,hj,((e.normal_iff l).mp hj.2).fusion l inferInstance inferInstance⟩

end CatLib.ClosedSimpleClasses.ExactFactorization
