/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:47:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwistSlide
public import CatLib.FusionCategory.Frobenius.IndAlgebra
public import CatLib.FusionCategory.Frobenius.CoinvariantTwist

/-! # Complementary twists on arbitrary ind-objects

Define the twist by its restriction to representable points. Every
invariant tensor factors through a pair of such points, so the
complementary-twist identity passes to the infinite bar terms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonObj Limits
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (t : BraidingTwist C)
local notation "J" => Ind.yoneda (C := C)

def indTwist (X : Ind C) : X ⟶ X :=
  IndTensor.desc (fun A x => (J).map (t.θ.hom.app A) ≫ x) (by
    intro A D f x
    have h : f ≫ t.θ.hom.app D = t.θ.hom.app A ≫ f := t.θ.hom.naturality f
    rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc])

@[reassoc] theorem indTwist_point {A : C} {X : Ind C} (x : (J).obj A ⟶ X) :
    x ≫ indTwist t X = (J).map (t.θ.hom.app A) ≫ x := by
  rw [indTwist, IndTensor.comp_desc]

theorem indTwist_natural {X Y : Ind C} (v : X ⟶ Y) :
    indTwist t X ≫ v = v ≫ indTwist t Y := by
  apply IndTensor.hom_ext
  intro A x
  rw [indTwist_point_assoc, ← Category.assoc x, indTwist_point]

theorem indTwist_slide (h : Slides t) (X Y : Ind C) (z : 𝟙_ (Ind C) ⟶ X ⊗ Y) :
    z ≫ indTwist t X ▷ Y = z ≫ X ◁ indTwist t Y := by
  obtain ⟨A,D,x,y,v,rfl⟩ := IndTensor.exists_pair (X := X) (Y := Y) (S := 𝟙_ C) z
  change _ ≫ IndTensor.push (indTwist t X) (𝟙 Y) = _ ≫ IndTensor.push (𝟙 X) (indTwist t Y)
  rw [Category.assoc, Category.assoc, IndTensor.pair_push, IndTensor.pair_push,
    Category.comp_id, Category.comp_id, indTwist_point, indTwist_point,
    ← IndTensor.pair_pre_left, ← IndTensor.pair_pre_right, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, h]

namespace BraidCoinvariants.IndAlgebra
variable (X : C) (ht : t.θ.hom.app X = 𝟙 X)
local notation "B" => total X
include ht

theorem indTwist_total : indTwist t B = 𝟙 B := by
  apply joint X
  intro i
  rw [indTwist_point, twist_obj X t ht]
  erw [(J).map_id (obj X i), Category.id_comp, Category.comp_id]

theorem indTwist_product : indTwist t (B ⊗ B) ≫ μ[B] = μ[B] := by
  rw [indTwist_natural, indTwist_total t X ht, Category.comp_id]

end BraidCoinvariants.IndAlgebra
end CatLib.Frobenius
