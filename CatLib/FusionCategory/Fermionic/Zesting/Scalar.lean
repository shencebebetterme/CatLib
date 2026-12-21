/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:07:23 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Plain

/-! # Tensorators with scalar factors in the associativity and braiding squares -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  [Preadditive D] [Linear ℂ D] [Preadditive E] [Linear ℂ E]
  {F : C ⥤ D} {G : D ⥤ E} {o : C → Bool} {p : D → Bool} {a v b w : ℂ}

def coeff (z : ℂ) (t : Bool) : ℂ := if t then z else 1

structure Scalar (F : C ⥤ D) (o : C → Bool) (a v : ℂ) where
  ε : 𝟙_ D ≅ F.obj (𝟙_ C)
  μ (X Y : C) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
  nat {X Y X' Y' : C} (l : X ⟶ X') (m : Y ⟶ Y') :
    (F.map l ⊗ₘ F.map m) ≫ (μ X' Y').hom = (μ X Y).hom ≫ F.map (l ⊗ₘ m)
  left (X : C) : (λ_ (F.obj X)).hom = ε.hom ▷ F.obj X ≫ (μ _ _).hom ≫ F.map (λ_ X).hom
  right (X : C) : (ρ_ (F.obj X)).hom = F.obj X ◁ ε.hom ≫ (μ _ _).hom ≫ F.map (ρ_ X).hom
  assoc (X Y Z : C) :
    (μ X Y).hom ▷ F.obj Z ≫ (μ _ _).hom ≫ F.map (α_ X Y Z).hom =
      coeff a (o X && o Y && o Z) •
        ((α_ _ _ _).hom ≫ F.obj X ◁ (μ Y Z).hom ≫ (μ _ _).hom)
  braid (X Y : C) : (μ X Y).hom ≫ F.map (β_ X Y).hom =
    coeff v (o X && o Y) • ((β_ _ _).hom ≫ (μ Y X).hom)

namespace Scalar
variable (u : Scalar F o a v) (t : Scalar G p b w)
attribute [reassoc] nat assoc braid

@[reassoc] theorem natL {X Y : C} (l : X ⟶ Y) (Z : C) :
    F.map l ▷ F.obj Z ≫ (u.μ Y Z).hom = (u.μ X Z).hom ≫ F.map (l ▷ Z) := by
  simpa only [F.map_id,tensorHom_id] using u.nat l (𝟙 Z)

@[reassoc] theorem natR (Z : C) {X Y : C} (l : X ⟶ Y) :
    F.obj Z ◁ F.map l ≫ (u.μ Z Y).hom = (u.μ Z X).hom ≫ F.map (Z ◁ l) := by
  simpa only [F.map_id,id_tensorHom] using u.nat (𝟙 Z) l

omit [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] in
theorem coeff_mul (a b : ℂ) (x : Bool) : coeff (a*b) x = coeff a x * coeff b x := by
  cases x <;> simp [coeff]

def comp [G.Linear ℂ] (d : ∀ X, p (F.obj X) = o X) : Scalar (F ⋙ G) o (a*b) (v*w) where
  ε := t.ε ≪≫ G.mapIso u.ε
  μ X Y := t.μ _ _ ≪≫ G.mapIso (u.μ X Y)
  nat l m := by
    simp only [Functor.comp_map,Iso.trans_hom,Functor.mapIso_hom,t.nat_assoc,
      Category.assoc,← G.map_comp,u.nat]
  left X := by
    simp only [Functor.comp_obj,Functor.comp_map,Iso.trans_hom,Functor.mapIso_hom,
      comp_whiskerRight,Category.assoc,t.natL_assoc,← G.map_comp,← u.left,← t.left]
  right X := by
    simp only [Functor.comp_obj,Functor.comp_map,Iso.trans_hom,Functor.mapIso_hom,
      whiskerLeft_comp,Category.assoc,t.natR_assoc,← G.map_comp,← u.right,← t.right]
  assoc X Y Z := by
    simp only [Functor.comp_obj,Functor.comp_map,Iso.trans_hom,Functor.mapIso_hom,
      comp_whiskerRight,whiskerLeft_comp,Category.assoc,t.natL_assoc,t.natR_assoc,
      ← G.map_comp,u.assoc,G.map_smul,Linear.comp_smul,coeff_mul]
    rw [G.map_comp,t.assoc_assoc,d,d,d,Linear.smul_comp,smul_smul,Category.assoc,Category.assoc]
  braid X Y := by
    simp only [Functor.comp_obj,Functor.comp_map,Iso.trans_hom,Functor.mapIso_hom,
      Category.assoc,← G.map_comp,u.braid,G.map_smul,Linear.comp_smul,coeff_mul]
    rw [G.map_comp,t.braid_assoc,Linear.smul_comp,d,d,smul_smul,Category.assoc]

def ordinary (F : C ⥤ D) [F.Braided] (o : C → Bool) : Scalar F o 1 1 where
  ε := Functor.Monoidal.εIso F
  μ := Functor.Monoidal.μIso F
  nat := Functor.LaxMonoidal.μ_natural F
  left := Functor.LaxMonoidal.left_unitality F
  right := Functor.LaxMonoidal.right_unitality F
  assoc X Y Z := by simp [coeff]
  braid X Y := by simp [coeff]

@[instance_reducible] def toMonoidal (u : Scalar F o 1 1) : F.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := u.ε
    μIso := u.μ
    μIso_hom_natural_left := u.natL
    μIso_hom_natural_right := fun X l => u.natR X l
    left_unitality := u.left
    right_unitality := u.right
    associativity := fun X Y Z => by simpa [coeff] using u.assoc X Y Z }

@[instance_reducible] def toBraided (u : Scalar F o 1 1) : F.Braided where
  toMonoidal := u.toMonoidal
  braided X Y := by
    have h := u.braid X Y
    simp only [coeff,ite_self,one_smul] at h
    exact h

end Scalar
end CatLib.Fermionic.Zest