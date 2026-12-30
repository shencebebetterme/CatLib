/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:45:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransportSquare
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Transporting tensor expressions along objectwise isomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.TransportSquare
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal]
  {X Y Z W : C} {X' Y' Z' W' : D}
  {x : X' ≅ F.obj X} {y : Y' ≅ F.obj Y} {z : Z' ≅ F.obj Z}
  {f : X ⟶ Y} {f' : X' ⟶ Y'}
set_option backward.isDefEq.respectTransparency false

def pair (x : X' ≅ F.obj X) (y : Y' ≅ F.obj Y) : X' ⊗ Y' ≅ F.obj (X ⊗ Y) :=
  (x ⊗ᵢ y) ≪≫ μIso F X Y

theorem Commutes.tensor {w : W' ≅ F.obj W} {h : Z ⟶ W} {h' : Z' ⟶ W'}
    (a : Commutes x y f f') (b : Commutes z w h h') :
    Commutes (pair x z) (pair y w) (f ⊗ₘ h) (f' ⊗ₘ h') := by
  unfold Commutes at *
  simp only [pair,Iso.trans_hom,tensorIso_hom,μIso_hom,← assoc,tensorHom_comp_tensorHom,a,b]
  rw [← tensorHom_comp_tensorHom,assoc,μ_natural,assoc]

theorem Commutes.right (a : Commutes x y f f') (z : Z' ≅ F.obj Z) :
    Commutes (pair x z) (pair y z) (f ▷ Z) (f' ▷ Z') := by
  rw [← tensorHom_id,← tensorHom_id]
  exact a.tensor (.id z)

theorem Commutes.left (a : Commutes x y f f') (z : Z' ≅ F.obj Z) :
    Commutes (pair z x) (pair z y) (Z ◁ f) (Z' ◁ f') := by
  rw [← id_tensorHom,← id_tensorHom]
  exact (Commutes.id z).tensor a

theorem associate (x : X' ≅ F.obj X) (y : Y' ≅ F.obj Y) (z : Z' ≅ F.obj Z) :
    Commutes (pair (pair x y) z) (pair x (pair y z)) (α_ X Y Z).hom (α_ X' Y' Z').hom := by
  simp only [Commutes,pair,Iso.trans_hom,tensorIso_hom,μIso_hom]
  rw [← tensorHom_comp_whiskerLeft,← tensorHom_comp_whiskerRight]
  simp only [assoc,Functor.LaxMonoidal.associativity,
    associator_naturality_assoc]

theorem leftUnit (x : X' ≅ F.obj X) :
    Commutes (pair (εIso F) x) x (λ_ X).hom (λ_ X').hom := by
  simp only [Commutes,pair,Iso.trans_hom,tensorIso_hom,μIso_hom,εIso_hom]
  rw [tensorHom_def',assoc,assoc,← Functor.LaxMonoidal.left_unitality F,leftUnitor_naturality]

theorem rightUnit (x : X' ≅ F.obj X) :
    Commutes (pair x (εIso F)) x (ρ_ X).hom (ρ_ X').hom := by
  simp only [Commutes,pair,Iso.trans_hom,tensorIso_hom,μIso_hom,εIso_hom]
  rw [tensorHom_def,assoc,assoc,← Functor.LaxMonoidal.right_unitality F,rightUnitor_naturality]

open BraidedCategory

variable [BraidedCategory C] [BraidedCategory D] {J : C ⥤ D} [J.Braided]
    {U V : D}

theorem Commutes.braid (x : U ≅ J.obj X) (y : V ≅ J.obj Y) :
    Commutes (pair x y) (pair y x) (β_ X Y).hom (β_ U V).hom := by
  simp only [Commutes,pair,Iso.trans_hom,tensorIso_hom,Functor.Monoidal.μIso_hom,Category.assoc,
    Functor.LaxBraided.braided,braiding_naturality_assoc]

end CatLib.TransportSquare
