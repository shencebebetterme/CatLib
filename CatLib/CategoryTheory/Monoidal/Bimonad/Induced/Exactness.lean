/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:54:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Reflexive
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.FusionLimit
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Monad.Comonadicity

/-! # The exactness conditions of Theorem 6.14 and both Beck comparisons -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Exactness
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
open Induced
open scoped ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C}

structure Base (C : Type*) [Category* C] [MonoidalCategory C] : Prop where
  eq : HasCoreflexiveEqualizers C
  coeq : HasReflexiveCoequalizers C
  left : ∀ X : C, PreservesCoreflexive (tensorLeft X)
  right : ∀ X : C, PreservesCoreflexive (tensorRight X)

structure A (T : Monad C) [IsBimonad T] : Prop where
  base : Base C
  left : LeftFusionInvertible T
  right : RightFusionInvertible T
  conservative : T.toFunctor.ReflectsIsomorphisms
  eq : PreservesCoreflexive T.toFunctor
  coeq : PreservesReflexive T.toFunctor

structure B (a : F ⊣ U) [F.OplaxMonoidal] : Prop where
  source : Base C
  target : Base D
  left : ∀ X M, IsIso (Adjunction.left a X M)
  right : ∀ M X, IsIso (Adjunction.right a M X)
  conservative : F.ReflectsIsomorphisms
  conservative' : U.ReflectsIsomorphisms
  eq : PreservesCoreflexive F
  coeq : PreservesReflexive U

structure Central (H : D) [ComonObj H] (b : LaxCentralCoalgebra H) : Prop where
  base : Base D
  comm : Δ[H] ≫ b.s H = Δ[H]
  crossing : ∀ X, IsIso (b.s X)
  conservative : (tensorLeft H).ReflectsIsomorphisms
  coeq : PreservesReflexive (tensorLeft H)

variable (a : F ⊣ U) [F.OplaxMonoidal]

theorem beck (p : B a) :
    (Monad.comparison a).IsEquivalence ∧ (Comonad.comparison a).IsEquivalence := by
  have := p.target.coeq
  have := p.source.eq
  have := p.conservative
  have := p.conservative'
  let : Monad.PreservesColimitOfIsReflexivePair U := ⟨fun _ _ f g _ => p.coeq f g⟩
  let : Comonad.PreservesLimitOfIsCoreflexivePair F := ⟨fun _ _ f g _ => p.eq f g⟩
  exact ⟨(Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms a).eqv,
    (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms a).eqv⟩

variable [U.Monoidal] [a.IsMonoidal]

theorem toMonad (p : B a) : A a.toMonad := by
  let := a.isLeftAdjoint
  let := a.isRightAdjoint
  have := p.conservative
  have := p.conservative'
  have pt : PreservesCoreflexive U := fun _ _ => by infer_instance
  have qt : PreservesReflexive F := fun _ _ => by infer_instance
  exact ⟨p.source,fun X => Adjunction.left_at a X (p.left X),
    fun X Y => Adjunction.right_at a Y (fun M => p.right M Y) X,
    inferInstanceAs (F ⋙ U).ReflectsIsomorphisms,PreservesCoreflexive.comp p.eq pt,
    PreservesReflexive.comp qt p.coeq⟩

end CatLib.Bimonad.Exactness
