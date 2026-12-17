/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:21:56 +08:00
-/
import CatLib.FusionCategory.Rigidity.CoefficientCrossing

/-! # One-variable comparison for a relative central coefficient -/

open CategoryTheory MonoidalCategory CatLib CatLib.DavydovYetter
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  (P R : D) (Q : RelativeCenter F)

example (X Y : C) :
    cross F ((step k F).obj Q) R X ▷ F.obj Y ≫ peel k F Q (R ⊗ F.obj X) Y =
      (α_ _ _ _).hom ≫ (R ⊗ ((step k F).obj Q).1) ◁ μ F X Y ≫ peel k F Q R (X ⊗ Y) ≫
        (R ◁ δ F X Y ≫ (α_ _ _ _).inv) ▷ Q.1 :=
  peel_merge k F Q R X Y

variable [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
  [∀ X Y : D, Module.Finite k (X ⟶ Y)] [HasRightDual R] [HasRightDual Q.1]

/-- Recover the unique map representing a given natural family. -/
example (a : F ⋙ tensorLeft P ⟶ F ⋙ tensorLeft R ⋙ tensorRight Q.1) :
    ∃! f : P ⟶ R ⊗ ((step k F).obj Q).1, ∀ X, f ▷ F.obj X ≫ peel k F Q R X = a.app X := by
  obtain ⟨f, hf⟩ := (peelEquiv k F P R Q).surjective a
  have h (X : C) : f ▷ F.obj X ≫ peel k F Q R X = a.app X := by
    rw [← peelEquiv_app, hf]
  exact ⟨f, h, fun g hg => peel_ext k F (Q := Q) fun X => (hg X).trans (h X).symm⟩

#print axioms crossIso
#print axioms cross_merge
#print axioms peelEquiv
#print axioms peelEquiv_app
#print axioms peel_merge
#print axioms peel_naturality
#print axioms peel_prefix
#print axioms peel_ext
