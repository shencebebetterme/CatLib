/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:37:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskChart
public import CatLib.FusionCategory.Frobenius.DiskPieces

/-! # Faces of the bar construction on finite homogeneous pieces -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open MonObj
local notation "P" => IndTensor.pair
variable {I : Type} [Fintype I]

section
variable {A B D E : C} {X Y Z : Ind C}

/-- Restriction of a map in the ind-completion to chosen finite pieces. -/
def Carries (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (f : X ⟶ Y) (g : A ⟶ B) : Prop :=
  x ≫ f = (J).map g ≫ y

namespace Carries
variable {x : Ind.yoneda.obj A ⟶ X} {y : Ind.yoneda.obj B ⟶ Y}
    {z : Ind.yoneda.obj D ⟶ Z} {f : X ⟶ Y} {g : A ⟶ B}

omit [FusionCategory ℂ C] [BraidedCategory C] in
theorem comp {l : Y ⟶ Z} {m : B ⟶ D} (h : Carries x y f g) (k : Carries y z l m) :
    Carries x z (f ≫ l) (g ≫ m) := by
  unfold Carries at *
  rw [← Category.assoc,h,Category.assoc,k,Functor.map_comp,Category.assoc]

theorem right (h : Carries x y f g) (u : (J).obj D ⟶ Z) :
    Carries (P x u) (P y u) (f ▷ Z) (g ▷ D) := by
  unfold Carries at *
  rw [right_map,h,IndTensor.pair_pre_left]

theorem left (h : Carries x y f g) (u : (J).obj D ⟶ Z) :
    Carries (P u x) (P u y) (Z ◁ f) (D ◁ g) := by
  unfold Carries at *
  rw [left_map,h,IndTensor.pair_pre_right]

theorem act [MonObj X] {u : (J).obj A ⟶ X} {v : (J).obj B ⟶ Y}
    {w : (J).obj D ⟶ Y} {l : X ⊗ Y ⟶ Y} {m : A ⊗ B ⟶ D}
    (h : Carries (P u v) w l m) (t : (J).obj E ⟶ X) :
    Carries (P u (P v t)) (P w t) (Hochschild.extend X l)
      ((α_ A B E).inv ≫ m ▷ E) := by
  exact (show Carries (P u (P v t)) (P (P u v) t)
    (α_ X Y X).inv (α_ A B E).inv from unassociate u v t).comp (h.right t)

omit [FusionCategory ℂ C] [BraidedCategory C] in
theorem point {U : C} (h : Carries x y f g) (v : U ⟶ A) :
    ((J).map v ≫ x) ≫ f = (J).map (v ≫ g) ≫ y := by
  rw [Category.assoc,h,Functor.map_comp,Category.assoc]

end Carries
end

def merge (a b : Index I) : Index I :=
  ⟨a.1 + b.1,a.2.val + b.2.val,by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp a.2.property
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp b.2.property
    exact Finset.mem_image.mpr ⟨concat u v,Finset.mem_univ _,by rw [content_concat,hu,hv]⟩⟩

variable (F : I → C) [HasBiproduct F]
local notation "T" => total (⨁ F)
variable (a b : Index I)

abbrev multiply : part F a ⊗ part F b ⟶ part F (merge a b) :=
  pieceMul F a.1 b.1 a.2.val b.2.val

theorem multiply_from :
    multiply F a b ≫ fromPiece F (a.1+b.1) (a.2.val+b.2.val) =
      (fromPiece F a.1 a.2.val ⊗ₘ fromPiece F b.1 b.2.val) ≫
        BraidCoinvariants.mul (⨁ F) a.1 b.1 := by
  rcases a with ⟨n,c,hc⟩
  rcases b with ⟨m,d,hd⟩
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hd
  exact pieceMul_fromPiece F u v

theorem product_face :
    Carries (P (inclusion F a) (inclusion F b)) (inclusion F (merge a b))
      μ[T] (multiply F a b) := by
  change P (pieceSlot F a.1 a.2.val) (pieceSlot F b.1 b.2.val) ≫ productMap (⨁ F) =
    (J).map (multiply F a b) ≫ pieceSlot F (a.1+b.1) (a.2.val+b.2.val)
  rw [pieceSlot,pieceSlot,pieceSlot,← IndTensor.pair_pre,Category.assoc,pair_productMap,
    ← Functor.map_comp_assoc,← Functor.map_comp_assoc,multiply_from]

theorem right_face {U : C} {X : Ind C} (x : (J).obj U ⟶ X) :
    Carries (P (P x (inclusion F a)) (inclusion F b))
      (P x (inclusion F (merge a b))) (Hochschild.right T X)
      ((α_ U (part F a) (part F b)).hom ≫ U ◁ multiply F a b) := by
  exact (show Carries (P (P x (inclusion F a)) (inclusion F b))
    (P x (P (inclusion F a) (inclusion F b))) (α_ X T T).hom (α_ U (part F a) (part F b)).hom
      from associate x _ _).comp ((product_face F a b).left x)

end CatLib.Frobenius.Disk
