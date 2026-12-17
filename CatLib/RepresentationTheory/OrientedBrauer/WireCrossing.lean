/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:51 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Structural

/-! # Decomposing block crossings into adjacent transpositions -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable {k : Type u} [CommRing k] (t : k) (σ : Option k)

/-- A single endpoint with its original orientation. -/
def atom (x : Bool) : Word t σ := if x then positive t σ else negative t σ

def color (σ : Option k) (x : Bool) := if x then true else dualColor σ true

/-- Reorient a single endpoint according to the presentation. -/
def atomIso : ∀ x, atom t σ x ≅ strand t σ (color σ x)
  | true => Iso.refl _
  | false => downIso t σ

local notation "w" => word t σ
local notation "L" => flatten t σ
local notation "a" => atom t σ
local notation "i" => atomIso t σ
local notation "V" => strand t σ

/-- Flattening a row consisting of one endpoint. -/
def singleChart (l : List Bool) :
    ∀ x, a x ⊗ w l ≅ w (color σ x :: l)
  | true => Iso.refl _
  | false => whiskerRightIso (downIso t σ) (w l)

theorem singleChart_hom (l : List Bool) (x : Bool) :
    (singleChart t σ l x).hom = (i x).hom ▷ w l := by
  cases x
  · rfl
  · exact (id_whiskerRight _ _).symm

/-- Flattening two adjacent endpoints. -/
def twoChart (x y : Bool) (l : List Bool) :
    (a x ⊗ a y) ⊗ w l ≅ w (color σ x :: color σ y :: l) :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (singleChart t σ l y) ≪≫
    singleChart t σ (color σ y :: l) x

theorem twoChart_hom (x y : Bool) (l : List Bool) :
    (twoChart t σ x y l).hom = ((i x).hom ⊗ₘ (i y).hom) ▷ w l ≫
      (α_ (V (color σ x)) (V (color σ y)) (w l)).hom := by
  rw [twoChart, Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom,
    singleChart_hom, singleChart_hom, MonoidalCategory.tensorHom_def',
    comp_whiskerRight, Category.assoc, associator_naturality_left,
    associator_naturality_middle_assoc]
  rfl

/-- Crossing two atomic endpoints in the flattened row. -/
theorem Encodes.cross_atoms (x y : Bool) : Encodes (β_ (a x) (a y)).hom := by
  intro l
  have h (x y : Bool) :
      Circuit ((twoChart t σ x y l).inv ≫ (β_ (a x) (a y)).hom ▷ w l ≫
        (twoChart t σ y x l).hom) := by
    have eq : (β_ (a x) (a y)).hom ▷ w l ≫ (twoChart t σ y x l).hom =
        (twoChart t σ x y l).hom ≫ exchange (V (color σ x)) (V (color σ y)) (w l) := by
      rw [twoChart_hom,twoChart_hom,exchange,Category.assoc,Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,braiding_naturality]
    rw [eq, Iso.inv_hom_id_assoc]
    exact Circuit.step (t := t) (σ := σ) (.swap (color σ x) (color σ y) l)
  cases x <;> cases y
  · exact h false false
  · exact h false true
  · exact h true false
  · exact h true true

namespace Encodes
variable {t σ}

theorem braid (X Y : Word t σ) : Encodes (β_ X Y).hom := by
  obtain ⟨x⟩ := X
  obtain ⟨y⟩ := Y
  induction x generalizing y with
  | empty =>
    erw [braiding_tensorUnit_left]
    exact (leftUnitor _).1.comp (rightUnitor _).2
  | tensor x z i₁ i₂ =>
    let X : Word t σ := ⟨x⟩
    let Z : Word t σ := ⟨z⟩
    let Y : Word t σ := ⟨y⟩
    change Encodes (β_ (X ⊗ Z) Y).hom
    rw [braiding_tensor_left_hom]
    exact (associator ..).1.comp ((left X (i₂ y)).comp ((associator ..).2.comp
      (((i₁ y).right Z).comp (associator ..).1)))
  | up | down =>
    suffices ∀ b : Bool, Encodes (β_ (a b) (⟨y⟩ : Word t σ)).hom by
      first | exact this true | exact this false
    intro b
    induction y with
    | empty =>
      erw [braiding_tensorUnit_right]
      exact (rightUnitor _).1.comp (leftUnitor _).2
    | up => exact cross_atoms t σ b true
    | down => exact cross_atoms t σ b false
    | tensor y z i₁ i₂ =>
      let Y : Word t σ := ⟨y⟩
      let Z : Word t σ := ⟨z⟩
      change Encodes (β_ (a b) (Y ⊗ Z)).hom
      rw [braiding_tensor_right_hom]
      exact (associator ..).2.comp ((i₁.right Z).comp ((associator ..).1.comp
        ((left Y i₂).comp (associator ..).2)))

end Encodes
end CatLib.OrientedBrauer
