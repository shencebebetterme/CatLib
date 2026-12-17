/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:24:32 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RealizeCenterProduct
public import CatLib.FusionCategory.Morita.TranslationIsomorphism

/-! # Bimodule equivalences as changes of central translation

The square for `J` identifies the translated crossing with the original
one followed by `α⁻¹`, for a monoidal automorphism `α` of the transported
functor. Conversely every such automorphism can be implemented by a
bimodule autoequivalence when the bimodule is invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralTranslationComparison
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FiniteSemisimpleBimoduleCategory

universe u
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    [M.rightActionDual.IsEquivalence] {F : Center C ⥤ Center D} [F.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))

/-- A bimodule autoequivalence induces a monoidal change of the central
transport `F` through its left and right lineators. -/
theorem exists_changeIso (J : BimoduleCategoryEquivalence C D M.carrier M.carrier) :
    ∃ α : F ≅ F, ∃ _ : α.hom.IsMonoidal,
      e.PreservedBy (reindexTranslation e α) J.functor := by
  let ff := J.toEquivalence.fullyFaithfulFunctor
  let t := e.pull J.functor ff
  obtain ⟨α,hα,ht⟩ := exists_iso M e t
  refine ⟨α,hα,fun Z m => ?_⟩
  let g := (α.hom.app Z).f
  let : IsIso g := inferInstanceAs (IsIso ((Center.forget D).map (α.hom.app Z)))
  let Y := (F.obj Z).1
  let T := J.functor.toFunctor
  have h : T.obj m ⊴ᵣ g ≫ μₗ T (mop Y) m = μₗ T (mop Y) m ≫ T.map (m ⊴ᵣ g) :=
    μₗ_naturality_left T g.mop m
  apply (cancel_mono (T.map (m ⊴ᵣ g))).mp
  erw [Category.assoc, ← Functor.map_comp, ht, e.pull_preservedBy J.functor ff,
    Category.assoc, ← h, ← Category.assoc, reindexTranslation_app]
  rfl

variable [IsAlgClosed k] [CharZero k]

/-- Every monoidal change `α : F ≅ F` on an invertible bimodule is realized
by a bimodule autoequivalence. -/
theorem exists_changeEquivalence (h : M.HasInverse) (α : F ≅ F) [α.hom.IsMonoidal] :
    ∃ J : BimoduleCategoryEquivalence C D M.carrier M.carrier,
      e.PreservedBy (reindexTranslation e α) J.functor :=
  h.exists_translation_equivalence e (reindexTranslation e α)

end CatLib.CentralTranslationComparison
