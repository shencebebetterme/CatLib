/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:45:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Transporting tensor expressions along objectwise isomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.TransportSquare
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal]
  {X Y Z W : C} {X' Y' Z' W' : D}
  {x : X' ≅ F.obj X} {y : Y' ≅ F.obj Y} {z : Z' ≅ F.obj Z} {w : W' ≅ F.obj W}
  {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
set_option backward.isDefEq.respectTransparency false

/-- Given identifications with two functor images, the second map represents
the image of the first. The identifications can vary with both endpoints. -/
def Commutes (x : X' ≅ F.obj X) (y : Y' ≅ F.obj Y) (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop :=
  f' ≫ y.hom = x.hom ≫ F.map f

def pair (x : X' ≅ F.obj X) (y : Y' ≅ F.obj Y) : X' ⊗ Y' ≅ F.obj (X ⊗ Y) :=
  (x ⊗ᵢ y) ≪≫ μIso F X Y

omit [F.Monoidal] [MonoidalCategory C] [MonoidalCategory D] in
theorem Commutes.comp (a : Commutes x y f f') (b : Commutes y z g g') :
    Commutes x z (f ≫ g) (f' ≫ g') := by
  unfold Commutes at *
  rw [assoc,b,← assoc,a,assoc,F.map_comp]

omit [F.Monoidal] [MonoidalCategory C] [MonoidalCategory D] in
theorem Commutes.inverse {i : X ≅ Y} {j : X' ≅ Y'} (a : Commutes x y i.hom j.hom) :
    Commutes y x i.inv j.inv := by
  unfold Commutes at *
  apply (cancel_epi j.hom).mp
  rw [Iso.hom_inv_id_assoc,← assoc,a,assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,comp_id]

theorem Commutes.right (a : Commutes x y f f') (z : Z' ≅ F.obj Z) :
    Commutes (pair x z) (pair y z) (f ▷ Z) (f' ▷ Z') := by
  unfold Commutes at *
  simp only [pair,Iso.trans_hom,tensorIso_hom,μIso_hom]
  rw [← assoc,whiskerRight_comp_tensorHom,a,← tensorHom_comp_whiskerRight,
    assoc,μ_natural_left,assoc]

theorem Commutes.left (a : Commutes x y f f') (z : Z' ≅ F.obj Z) :
    Commutes (pair z x) (pair z y) (Z ◁ f) (Z' ◁ f') := by
  unfold Commutes at *
  simp only [pair,Iso.trans_hom,tensorIso_hom,μIso_hom]
  rw [← assoc,whiskerLeft_comp_tensorHom,a,← tensorHom_comp_whiskerLeft,
    assoc,μ_natural_right,assoc]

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

end CatLib.TransportSquare
