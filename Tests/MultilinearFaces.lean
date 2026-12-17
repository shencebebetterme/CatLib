/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:24:06 +08:00
-/
import CatLib.FusionCategory.Rigidity.MultilinearFaces

/-! # Evaluation of the internal and last faces in every degree -/

open CategoryTheory MonoidalCategory CatLib CatLib.DavydovYetter CatLib.DavydovYetter.Multilinear

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    [Preadditive D] [MonoidalPreadditive D] (B : RelativeCenter F)
    {n : ℕ} {P R : D}

example (g : P ⟶ R ⊗ (Cobar.term (step k F) B n).1) :
    expand k F B (n := n+1) (g ≫ R ◁ (Cobar.d B (point k F) n).f) =
      remaining B (expand k F B g) :=
  expand_remaining k F B g

#print axioms CatLib.DavydovYetter.Multilinear.oneStep_cross
#print axioms CatLib.DavydovYetter.Multilinear.expand_sub
#print axioms CatLib.DavydovYetter.Multilinear.expand_remaining
