/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:54:39 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Transport of equations in tensor coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.TensorTransport
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Functor.Monoidal
set_option maxHeartbeats 900000
set_option backward.defeqAttrib.useBackward true
variable {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [MonoidalCategory E]
  {F : D ⥤ E} [F.Monoidal]
  {X Y Z T L M N U V A B : D} {X' Y' Z' T' L' M' N' U' V' A' B' : E}
set_option backward.isDefEq.respectTransparency false

/-- An identification of two tensor products, using the oplax tensorator. -/
def tensor (x : F.obj X ≅ X') (y : F.obj Y ≅ Y') :
    F.obj (X ⊗ Y) ≅ X' ⊗ Y' := (μIso F X Y).symm ≪≫ (x ⊗ᵢ y)

scoped infixr:70 " ⊠ᵗ " => CatLib.TensorTransport.tensor

abbrev point (F : D ⥤ E) (X : D) := Iso.refl (F.obj X)

def Tracks (x : F.obj X ≅ X') (y : F.obj Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  F.map f ≫ y.hom = x.hom ≫ g

def send (x : F.obj X ≅ X') (y : F.obj Y ≅ Y') (f : X ≅ Y) : X' ≅ Y' :=
  x.symm ≪≫ F.mapIso f ≪≫ y

variable {x : F.obj X ≅ X'} {y : F.obj Y ≅ Y'} {z : F.obj Z ≅ Z'}
    {f : X ⟶ Y} {g : X' ⟶ Y'}

namespace Tracks
section
omit [MonoidalCategory D] [MonoidalCategory E] [F.Monoidal]

theorem sent (x : F.obj X ≅ X') (y : F.obj Y ≅ Y') (f : X ≅ Y) :
    Tracks x y f.hom (send x y f).hom := by simp [Tracks,send]

theorem eq (a : Tracks x y f g) {u : X ⟶ Y} {v : X' ⟶ Y'} (b : Tracks x y u v)
    (e : f = u) : g = v := by
  subst u
  exact (cancel_epi x.hom).mp (a.symm.trans b)

theorem point_map (F : D ⥤ E) (f : X ⟶ Y) : Tracks (point F X) (point F Y) f (F.map f) := by
  simp [Tracks,point]

theorem ident (x : F.obj X ≅ X') : Tracks x x (𝟙 X) (𝟙 X') := by simp [Tracks]

theorem comp (a : Tracks x y f g) {u : Y ⟶ Z} {v : Y' ⟶ Z'} (b : Tracks y z u v) :
    Tracks x z (f ≫ u) (g ≫ v) := by
  unfold Tracks at *
  rw [Functor.map_comp,assoc,b,← assoc,a,assoc]

end

theorem tensor_map (a : Tracks x y f g) {t : F.obj T ≅ T'} {u : Z ⟶ T} {v : Z' ⟶ T'}
    (b : Tracks z t u v) : Tracks (x ⊠ᵗ z) (y ⊠ᵗ t) (f ⊗ₘ u) (g ⊗ₘ v) := by
  unfold Tracks at *
  change F.map _ ≫ δ F _ _ ≫ (y.hom ⊗ₘ t.hom) =
    (δ F _ _ ≫ (x.hom ⊗ₘ z.hom)) ≫ _
  rw [← δ_natural_assoc,assoc,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,a,b]

theorem left (a : Tracks x y f g) (z : F.obj Z ≅ Z') :
    Tracks (z ⊠ᵗ x) (z ⊠ᵗ y) (Z ◁ f) (Z' ◁ g) := by
  simpa only [id_tensorHom] using (ident z).tensor_map a

theorem right (a : Tracks x y f g) (z : F.obj Z ≅ Z') :
    Tracks (x ⊠ᵗ z) (y ⊠ᵗ z) (f ▷ Z) (g ▷ Z') := by
  simpa only [tensorHom_id] using a.tensor_map (ident z)

theorem associator (x : F.obj X ≅ X') (y : F.obj Y ≅ Y') (z : F.obj Z ≅ Z') :
    Tracks ((x ⊠ᵗ y) ⊠ᵗ z) (x ⊠ᵗ y ⊠ᵗ z) (α_ X Y Z).hom (α_ X' Y' Z').hom := by
  change F.map _ ≫ δ F _ _ ≫ (x.hom ⊗ₘ (δ F _ _ ≫ (y.hom ⊗ₘ z.hom))) =
    (δ F _ _ ≫ ((δ F _ _ ≫ (x.hom ⊗ₘ y.hom)) ⊗ₘ z.hom)) ≫ _
  have p := Functor.OplaxMonoidal.associativity_assoc F X Y Z
    (x.hom ⊗ₘ (y.hom ⊗ₘ z.hom))
  simpa only [← associator_naturality,← tensorHom_id,← id_tensorHom,
    tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom,id_comp,assoc] using p.symm

omit [MonoidalCategory D] [MonoidalCategory E] [F.Monoidal] in
theorem inv {f : X ≅ Y} {g : X' ≅ Y'} (a : Tracks x y f.hom g.hom) :
    Tracks y x f.inv g.inv := by
  unfold Tracks at *
  apply (cancel_epi (F.map f.hom)).mp
  rw [← assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,id_comp,← assoc,a,assoc,Iso.hom_inv_id,comp_id]

theorem delta {C : Type*} [Category* C] [MonoidalCategory C] (J : C ⥤ D) [J.Monoidal]
    (F : D ⥤ E) [F.Monoidal] (V W : C) :
    Tracks (point F (J.obj (V ⊗ W))) (point F (J.obj V) ⊠ᵗ point F (J.obj W))
      (δ J V W) (δ (J ⋙ F) V W) := by
  change F.map _ ≫ δ F _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ F.map _ ≫ δ F _ _
  simp only [id_tensorHom,whiskerLeft_id,id_comp,comp_id]

end Tracks

end CatLib.TensorTransport
