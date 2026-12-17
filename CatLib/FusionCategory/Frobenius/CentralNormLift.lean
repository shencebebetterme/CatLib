/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralNormPresentation

/-! # The central comparison from a braided lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E] {q : PivotalStructure D}
    {p : PivotalStructure E} {w : AbsoluteValue k ℝ≥0}
    {F : D ⥤ E} [F.Monoidal]

variable [BraidedCategory D]

/-- The half-braiding test used by the norm construction follows from
the braided functor into the Drinfeld center. -/
def ofBraided (H : D ⥤ Center E) [H.Braided] :
    CentralLift (k := k) (H ⋙ Center.forget E) where
  half A := (H.obj A).2
  braid A B := by
    have h := congrArg (Center.forget E).map
      (show μ H A B ≫ H.map (β_ A B).hom =
        (β_ (H.obj A) (H.obj B)).hom ≫ μ H B A by rw [H.map_braiding, μ_δ_assoc])
    simp only [Functor.map_comp] at h
    simp only [comp_μ, Center.forget_μ, Functor.comp_map]
    erw [Category.id_comp, Category.id_comp]
    exact h

end CatLib.Frobenius.CentralNorm
