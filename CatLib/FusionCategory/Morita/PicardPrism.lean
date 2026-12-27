/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:12:31 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardNerve
public import CatLib.FusionCategory.Morita.PicardPresentation
public import CatLib.FusionCategory.Morita.BrauerPicardPrism

/-! # Lifting transport along a trivialized Picard prism -/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory CategoricalGroup.Pentagon
open Functor.LaxMonoidal
open BrauerPicard (ofProduct)
open scoped CategoryTheory.Prod Classical MonoidalLeftAction
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

/-- Trivializations of the vertical edges yield a comparison of the two
underlying Brauer–Picard diagrams by arrows lifting to module equivalences. -/
theorem compare_transport {I J : Type*} [Category* I] [Category* J]
    (y : (pentagon k C).Diagram I) {F H : J ⥤ I} (τ : F ⟶ H)
    (v : ∀ i, y.obj (τ.app i) ≅ 𝟙_ (PicardModule k C)) :
    ∃ z : BrauerPicard.Comparison (forgetDiagram (y.comap F)).toDiagramFrame
        (forgetDiagram (y.comap H)), ∀ {i j} (f : i ⟶ j),
      ((y.comap F).obj f).presentation.Lifts ((y.comap H).obj f).presentation
        (BrauerPicard.ofEquivalence (z.J f)) := by
  let a {i j : J} (f : i ⟶ j) := (toBrauerPicard k C).map (y.transport τ v f)
  have w {i j l : J} {f : i ⟶ j} {g : j ⟶ l} {h : i ⟶ l} (p : f ≫ g = h) :
      ofProduct ((y.comap F).comp p).val ≫ a h =
      (a f ⊗ₘ a g) ≫ ofProduct ((y.comap H).comp p).val := by
    have t := y.transport_comp τ v p
    change ((y.comap F).comp p).property.toHom ≫ _ = _ ≫ ((y.comap H).comp p).property.toHom at t
    unfold a
    erw [← ((y.comap F).comp p).property.map_toHom, ← ((y.comap H).comp p).property.map_toHom, μ_natural_assoc,
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, t]
    rfl
  let z : BrauerPicard.Comparison (forgetDiagram (y.comap F)).toDiagramFrame
      (forgetDiagram (y.comap H)) := BrauerPicard.Comparison.ofHom a w
  refine ⟨z,?_⟩
  intro i j f
  rw [show BrauerPicard.ofEquivalence (z.J f) = a f from
    (BrauerPicard.ofEquivalence_surjective (a f)).choose_spec]
  exact Presentation.Lifts.of_map _

end CatLib.PicardModule
