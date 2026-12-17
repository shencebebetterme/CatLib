/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:49:11 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braidings from two families of factors

With the first crossing fixed, three tables of isomorphisms remain. The
hexagons prescribe all crossings from these tables. This version allows
arbitrary choices of tensor decompositions and nontrivial associators.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
variable {C A B : Type*} [Category* C] [MonoidalCategory C]

structure TensorFactors (C A B : Type*) [Category* C] [MonoidalCategory C] where
  first : A → C
  second : B → C
  left : C → A
  right : C → B
  decompose (X : C) : X ≅ first (left X) ⊗ second (right X)

namespace TensorFactors
variable (P : TensorFactors C A B)
local notation "Cross" X:max Y:max => (X ⊗ Y ≅ Y ⊗ X)

@[ext] structure Triple where
  lower (i : A) (g : B) : Cross (P.first i) (P.second g)
  upper (g : B) (i : A) : Cross (P.second g) (P.first i)
  exchange (g h : B) : Cross (P.second g) (P.second h)

def extract (b : BraidedCategory C) : P.Triple where
  lower i g := β_ (P.first i) (P.second g)
  upper g i := β_ (P.second g) (P.first i)
  exchange g h := β_ (P.second g) (P.second h)

def crossLeft {X Y Z : C} (f : Cross X Z) (g : Cross Y Z) : Cross (X ⊗ Y) Z :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ g ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso f _ ≪≫ α_ _ _ _

def crossRight {X Y Z : C} (f : Cross X Y) (g : Cross X Z) : Cross X (Y ⊗ Z) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso f _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ g ≪≫ (α_ _ _ _).symm

variable {P} (c : ∀ i j, Cross (P.first i) (P.first j)) (t : P.Triple)

def Triple.crossing (X Y : C) : Cross X Y :=
  (P.decompose X ⊗ᵢ P.decompose Y) ≪≫
    crossLeft (crossRight (c (P.left X) (P.left Y)) (t.lower (P.left X) (P.right Y)))
      (crossRight (t.upper (P.right X) (P.left Y)) (t.exchange (P.right X) (P.right Y))) ≪≫
    (P.decompose Y ⊗ᵢ P.decompose X).symm

def Over (b : BraidedCategory C) : Prop :=
  ∀ i j, β_ (P.first i) (P.first j) = c i j

theorem recover (b : BraidedCategory C) (h : Over (P := P) c b) (X Y : C) :
    (P.extract b).crossing c X Y = β_ X Y := by
  apply Iso.ext
  dsimp only [Triple.crossing, extract]
  unfold Over at h
  simp only [Iso.trans_hom, Iso.symm_hom, ← h]
  rw [← Category.assoc, Iso.comp_inv_eq]
  refine Eq.trans ?_ (braiding_naturality (P.decompose X).hom (P.decompose Y).hom)
  rw [braiding_tensor_left_hom]
  simp only [crossLeft, crossRight, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, braiding_tensor_right_hom]
  rfl

/-- Tests use only the three tables and the chosen neutral crossing. -/
structure Triple.Valid : Prop where
  neutral (i j : A) : t.crossing c (P.first i) (P.first j) = c i j
  lower (i : A) (g : B) : t.crossing c (P.first i) (P.second g) = t.lower i g
  upper (g : B) (i : A) : t.crossing c (P.second g) (P.first i) = t.upper g i
  exchange (g h : B) : t.crossing c (P.second g) (P.second h) = t.exchange g h
  natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (t.crossing c X' Y').hom = (t.crossing c X Y).hom ≫ (g ⊗ₘ f)
  forward (X Y Z : C) :
    t.crossing c X (Y ⊗ Z) = crossRight (t.crossing c X Y) (t.crossing c X Z)
  reverse (X Y Z : C) :
    t.crossing c (X ⊗ Y) Z = crossLeft (t.crossing c X Z) (t.crossing c Y Z)

theorem valid (b : BraidedCategory C) (h : Over (P := P) c b) :
    (P.extract b).Valid c := by
  have e := recover c b h
  constructor <;> intros <;> simp only [e]
  · apply h
  · rfl
  · rfl
  · rfl
  · apply braiding_naturality
  · exact Iso.ext (braiding_tensor_right_hom ..)
  · exact Iso.ext (braiding_tensor_left_hom ..)

@[instance_reducible] def Triple.braiding (h : t.Valid c) : BraidedCategory C where
  braiding := t.crossing c
  braiding_naturality_left f Z := by simpa using h.natural f (𝟙 Z)
  braiding_naturality_right X _ _ f := by simpa using h.natural (𝟙 X) f
  hexagon_forward X Y Z := by
    rw [h.forward]
    simp [crossRight]
  hexagon_reverse X Y Z := by
    rw [h.reverse]
    simp [crossLeft]

/-- Parametrization by crossings of the factors, with the first table fixed. -/
def classification : {b : BraidedCategory C // Over (P := P) c b} ≃
    {t : P.Triple // t.Valid c} where
  toFun b := ⟨P.extract b.val,valid c b.val b.property⟩
  invFun t := ⟨t.val.braiding c t.property,t.property.neutral⟩
  left_inv := by
    rintro ⟨b,h⟩
    apply Subtype.ext
    have eq := funext fun X => funext (recover c b h X)
    cases b
    simp only [Triple.braiding, eq]
  right_inv := by
    rintro ⟨⟨l,u,r⟩,h⟩
    apply Subtype.ext
    apply Triple.ext
    · exact funext fun i => funext (h.lower i)
    · exact funext fun g => funext (h.upper g)
    · exact funext fun g => funext (h.exchange g)

end TensorFactors
end CatLib
