/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:54:11 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Raw

/-! # Transporting a homogeneous morphism through a braided tensor functor -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
open Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]
variable {J : C ⥤ D} [J.Braided] [J.Linear ℂ] {f : C} {g : D}

def combine {X Y : C} {U V : D} (x : U ≅ J.obj X) (y : V ≅ J.obj Y) :
    U ⊗ V ≅ J.obj (X ⊗ Y) := (x ⊗ᵢ y) ≪≫ μIso J X Y

def Commutes {X Y : C} {U V : D} (x : U ≅ J.obj X) (y : V ≅ J.obj Y)
    (a : X ⟶ Y) (b : U ⟶ V) : Prop := b ≫ y.hom = x.hom ≫ J.map a

namespace Commutes
set_option linter.unusedSectionVars false
variable {X Y Z X' Y' : C} {U V W U' V' : D} {x : U ≅ J.obj X} {y : V ≅ J.obj Y}
  {z : W ≅ J.obj Z} {x' : U' ≅ J.obj X'} {y' : V' ≅ J.obj Y'}
  {a : X ⟶ Y} {b : U ⟶ V}

theorem id (x : U ≅ J.obj X) : Commutes (J := J) x x (𝟙 _) (𝟙 _) := by simp [Commutes]

theorem comp {c : Y ⟶ Z} {d : V ⟶ W} (u : Commutes x y a b) (v : Commutes y z c d) :
    Commutes x z (a ≫ c) (b ≫ d) := by
  unfold Commutes at *
  rw [Category.assoc,v,← Category.assoc,u,Category.assoc,Functor.map_comp]

theorem smul (u : Commutes x y a b) (k : ℂ) : Commutes x y (k • a) (k • b) := by
  unfold Commutes at *
  rw [Linear.smul_comp,u,Functor.map_smul,Linear.comp_smul]

theorem tensor {c : X' ⟶ Y'} {d : U' ⟶ V'} (u : Commutes x y a b)
    (v : Commutes x' y' c d) :
    Commutes (combine x x') (combine y y') (a ⊗ₘ c) (b ⊗ₘ d) := by
  unfold Commutes at *
  simp only [combine,Iso.trans_hom,tensorIso_hom,μIso_hom,← Category.assoc,
    tensorHom_comp_tensorHom,u,v]
  rw [← tensorHom_comp_tensorHom,Category.assoc,μ_natural,Category.assoc]

theorem left (t : W ≅ J.obj Z) (u : Commutes x y a b) :
    Commutes (combine t x) (combine t y) (Z ◁ a) (W ◁ b) := by
  rw [← id_tensorHom,← id_tensorHom]
  exact (id t).tensor u

theorem right (u : Commutes x y a b) (t : W ≅ J.obj Z) :
    Commutes (combine x t) (combine y t) (a ▷ Z) (b ▷ W) := by
  rw [← tensorHom_id,← tensorHom_id]
  exact u.tensor (id t)

theorem symm {e : X ≅ Y} {i : U ≅ V} (u : Commutes x y e.hom i.hom) :
    Commutes y x e.inv i.inv := by
  unfold Commutes at *
  rw [← cancel_epi i.hom,Iso.hom_inv_id_assoc,← Category.assoc,u,Category.assoc,
    ← Functor.map_comp,Iso.hom_inv_id,J.map_id,Category.comp_id]

theorem braid (x : U ≅ J.obj X) (y : V ≅ J.obj Y) :
    Commutes (combine x y) (combine y x) (β_ X Y).hom (β_ U V).hom := by
  simp only [Commutes,combine,Iso.trans_hom,tensorIso_hom,μIso_hom,Category.assoc,
    Functor.LaxBraided.braided,braiding_naturality_assoc]

theorem assoc (x : U ≅ J.obj X) (y : V ≅ J.obj Y) (z : W ≅ J.obj Z) :
    Commutes (combine (combine x y) z) (combine x (combine y z)) (α_ X Y Z).hom (α_ U V W).hom := by
  simp only [Commutes,combine,Iso.trans_hom,tensorIso_hom,μIso_hom]
  rw [show ((x.hom ⊗ₘ y.hom) ≫ μ J X Y) ⊗ₘ z.hom =
    ((x.hom ⊗ₘ y.hom) ⊗ₘ z.hom) ≫ μ J X Y ▷ _ by
      rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id],
    show x.hom ⊗ₘ ((y.hom ⊗ₘ z.hom) ≫ μ J Y Z) =
    (x.hom ⊗ₘ (y.hom ⊗ₘ z.hom)) ≫ _ ◁ μ J Y Z by
      rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id]]
  simp only [Category.assoc,Functor.LaxMonoidal.associativity,associator_naturality_assoc]

end Commutes
end CatLib.Fermionic.Zest