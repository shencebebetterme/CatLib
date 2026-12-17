/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:21:17 +08:00
-/
import CatLib.FusionCategory.Rigidity.CobarFaces

/-! # Test the cobar face formulas without a characteristic-zero assumption -/

open CategoryTheory MonoidalCategory CatLib CatLib.DavydovYetter

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

example {P Q : RelativeCenter F} (f : P ⟶ (step k F).obj Q) (R : D) (X : C) :
    (R ◁ f.f) ▷ F.obj X ≫ peel k F Q R X =
      cross F P R X ≫ (R ⊗ F.obj X) ◁ (f.f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom) :=
  peel_comp k F f R X

variable [Preadditive D] [MonoidalPreadditive D] (Q : RelativeCenter F)

local notation "T" => Cobar.term (step k F) Q
local notation "d" => Cobar.d Q (point k F)

example (R : D) (X : C) :
    (R ◁ (d 0).f) ▷ F.obj X ≫ peel k F Q R X = cross F Q R X :=
  peel_d_zero k F Q R X

example (n : ℕ) (R : D) (X : C) :
    (R ◁ (d (n+1)).f) ▷ F.obj X ≫ peel k F (T (n+1)) R X =
      cross F (T (n+1)) R X - peel k F (T n) R X ≫ (R ⊗ F.obj X) ◁ (d n).f :=
  peel_d_succ k F Q n R X

#print axioms CatLib.DavydovYetter.cross_coefficient
#print axioms CatLib.DavydovYetter.peel_comp
#print axioms CatLib.DavydovYetter.peel_central
#print axioms CatLib.DavydovYetter.peel_d_zero
#print axioms CatLib.DavydovYetter.peel_d_succ
