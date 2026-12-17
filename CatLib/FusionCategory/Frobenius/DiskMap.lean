/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:34:26 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Comparing disk operators under a braided monoidal functor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiskMap
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C D : Type*} [Category* C]
    [Category* D]
    {A B X Y U : C} {A' B' X' Y' U' : D} {F : C ⥤ D}
    {a : A' ≅ F.obj A} {b : B' ≅ F.obj B} {u : U' ≅ F.obj U}
    {f : A ⟶ B} {g : A' ⟶ B'}

def Square (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  a.hom ≫ F.map f = g ≫ b.hom

theorem Square.comp {p : B ⟶ U} {q : B' ⟶ U'}
    (h : Square a b f g) (k : Square b u p q) : Square a u (f ≫ p) (g ≫ q) := by
  unfold Square at *
  rw [F.map_comp,← Category.assoc,h,Category.assoc,k,Category.assoc]

theorem Square.symm {p : B ⟶ A} {q : B' ⟶ A'} (h : Square a b f g)
    (hf : f ≫ p = 𝟙 A) (hq : q ≫ g = 𝟙 B') : Square b a p q := by
  unfold Square at *
  rw [← Category.id_comp b.hom,← hq,Category.assoc q,← h,Category.assoc,Category.assoc,
    ← F.map_comp,hf,F.map_id,Category.comp_id]

theorem identity (a : A' ≅ F.obj A) : Square a a (𝟙 _) (𝟙 _) := by simp [Square]

variable [MonoidalCategory C] [MonoidalCategory D]
section
variable [F.Monoidal]

def combine (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) :
    A' ⊗ B' ≅ F.obj (A ⊗ B) := (a ⊗ᵢ b) ≪≫ μIso F _ _

theorem Square.tensor {x : X' ≅ F.obj X} {y : Y' ≅ F.obj Y}
    {p : X ⟶ Y} {q : X' ⟶ Y'} (h : Square a b f g) (k : Square x y p q) :
    Square (combine a x) (combine b y) (f ⊗ₘ p) (g ⊗ₘ q) := by
  unfold Square at *
  simp only [combine,Iso.trans_hom,tensorIso_hom,μIso_hom,Category.assoc]
  rw [← μ_natural,tensorHom_comp_tensorHom_assoc,h,k,tensorHom_comp_tensorHom_assoc]

theorem associate (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) (u : U' ≅ F.obj U) :
    Square (combine (combine a b) u) (combine a (combine b u))
      (α_ A B U).hom (α_ A' B' U').hom := by
  simp only [Square,combine,Iso.trans_hom,tensorIso_hom,μIso_hom,Category.assoc]
  rw [← tensorHom_comp_whiskerRight,← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc,Functor.LaxMonoidal.associativity,associator_naturality_assoc]

end

theorem swap [BraidedCategory C] [BraidedCategory D] [F.Braided]
    (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) :
    Square (combine a b) (combine b a) (β_ A B).hom (β_ A' B').hom := by
  simp only [Square,combine,Iso.trans_hom,tensorIso_hom,μIso_hom,Category.assoc,
    Functor.LaxBraided.braided,braiding_naturality_assoc]

end CatLib.Frobenius.DiskMap
