/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:11:24 +08:00
-/
module

import CatLib.FusionCategory.Morita.PicardInterpolation
import CatLib.FusionCategory.Morita.PicardPrism
import CatLib.TensorCategory.Center.RestrictPicardModule

/-! Interpolation applies in either direction, with a chosen object
of an arbitrary indexing category. -/

open CategoryTheory MonoidalCategory CatLib CatLib.CategoricalGroup.Pentagon
open PicardModule
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {I : Type w} [Category.{v} I]
    {x y : (PicardModule.pentagon k C).Diagram I}

example (i : I)
    (z : BrauerPicard.Comparison (forgetDiagram x).toDiagramFrame (forgetDiagram y))
    (h : z.pull = forgetDiagram x)
    (hz : ∀ {a b : I} (f : a ⟶ b), (x.obj f).presentation.Lifts (y.obj f).presentation
      (BrauerPicard.ofEquivalence (z.J f))) :
    Diagram.Related i x y ∧ Diagram.Related i y x := by
  refine ⟨related_of_comparison i z h hz, related_of_comparison i z.symm (z.symm_pull h) ?_⟩
  intro a b f
  change (y.obj f).presentation.Lifts (x.obj f).presentation
    (BrauerPicard.ofEquivalence (z.J f).symm)
  erw [BrauerPicard.ofEquivalence_symm]
  exact (hz f).symm

example {J : Type*} [Category* J] {F H : J ⥤ I} (τ : F ⟶ H)
    (v : ∀ i, y.obj (τ.app i) ≅ 𝟙_ (PicardModule k C)) :
    ∃ z : BrauerPicard.Comparison (forgetDiagram (y.comap F)).toDiagramFrame
        (forgetDiagram (y.comap H)), ∀ {i j} (f : i ⟶ j),
      ∃ a : (y.comap F).obj f ⟶ (y.comap H).obj f,
        (toBrauerPicard k C).map a = BrauerPicard.ofEquivalence (z.J f) := by
  obtain ⟨z,h⟩ := compare_transport y τ v
  exact ⟨z,fun f => (h f).eq_map⟩

-- Restriction of a module and transport of a whole diagram coexist.
#print axioms CatLib.PicardModule.pull
#print axioms CatLib.PicardModule.pullDiagram
#print axioms CatLib.PicardModule.forget_pullDiagram
