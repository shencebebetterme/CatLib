/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:05:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Monadic

/-! # Beck's theorem restricted to reflexive split pairs -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {D : Type*} [Category.{v} D] {F : C ⥤ D} {U : D ⥤ C}

open Monad Monad.MonadicityInternal

theorem beck (a : F ⊣ U) [U.ReflectsIsomorphisms]
    (p : ∀ {A B : D} (f g : A ⟶ B) [IsReflexivePair f g] [U.IsSplitPair f g],
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) U) :
    (Monad.comparison a).IsEquivalence := by
  have : ∀ M : a.toMonad.Algebra,
      HasCoequalizer (F.map M.a) (a.counit.app (F.obj M.A)) :=
    fun M => (p _ _).1
  have h : ∀ M : a.toMonad.Algebra,
      PreservesColimit (parallelPair (F.map M.a) (a.counit.app (F.obj M.A))) U :=
    fun M => (p _ _).2
  let b := comparisonAdjunction a
  have : ∀ M, IsIso (b.unit.app M) := by
    intro M
    refine @Monad.algebra_iso_of_iso _ _ _ _ _ _ ?_
    unfold b
    rw [comparisonAdjunction_unit_f]
    exact (IsColimit.coconePointUniqueUpToIso (beckCoequalizer M)
      (unitColimitOfPreservesCoequalizer M)).isIso_hom
  have : ∀ Y, IsIso (b.counit.app Y) := by
    intro Y
    have := h ((Monad.comparison a).obj Y)
    have : ReflectsColimit (parallelPair (F.map (U.map (a.counit.app Y)))
        (a.counit.app (F.obj (U.obj Y)))) U :=
      reflectsColimit_of_reflectsIsomorphisms
        (parallelPair (F.map ((Monad.comparison a).obj Y).a)
          (a.counit.app (F.obj ((Monad.comparison a).obj Y).A))) U
    unfold b
    rw [comparisonAdjunction_counit_app]
    exact (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (counitCoequalizerOfReflectsCoequalizer a Y)).isIso_hom
  exact b.toEquivalence.isEquivalence_inverse

end CatLib.Bimonad.Cross
