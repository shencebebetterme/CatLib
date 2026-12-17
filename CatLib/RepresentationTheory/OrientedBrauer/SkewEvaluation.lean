/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:48:40 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingIndependence
public import CatLib.RepresentationTheory.OrientedBrauer.OddPoint

/-! # Evaluating skew diagrams

After forgetting the involution, the elementary crossings of odd strands
carry the sign of a transposition. Cups retain the ordinary row pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer.Skew
open CategoryTheory MonoidalCategory PartitionDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [NeZero (2:k)] (t : k)
local notation "F" => evaluateOdd t
local notation "S" => some (-1:k)

def strandIso (x : Bool) : (F).obj (strand t S x) ≅ point (-t) := by
  cases x <;> exact Iso.refl _

def wordIso : ∀ l : List Bool, (F).obj (word t S l) ≅ placeRow (-t) l
  | [] => Iso.refl _
  | x :: l => strandIso t x ⊗ᵢ wordIso l

theorem wordIso_cons (x : Bool) (l : List Bool) :
    (wordIso t (x :: l)).hom =
      ((strandIso t x).hom ⊗ₘ (wordIso t l).hom) := rfl

theorem map_left (X : Word t S) {Y Z : Word t S} (f : Y ⟶ Z) :
    (F).map (X ◁ f) = (F).obj X ◁ (F).map f := by
  obtain ⟨f⟩ := f
  rfl

theorem map_exchange (x y : Bool) (Z : Word t S) :
    (F).map (exchange (strand t S x) (strand t S y) Z) =
      (-1:k) • exchange ((F).obj (strand t S x)) ((F).obj (strand t S y)) ((F).obj Z) := by
  cases x <;> cases y <;>
    change (α_ (point (-t)) (point (-t)) ((F).obj Z)).inv ≫
      ((Involutions.parity (Row (-t))).cross k (oddPoint (-t))
        (oddPoint (-t))).app Involutions.star ▷ (F).obj Z ≫
      (α_ (point (-t)) (point (-t)) ((F).obj Z)).hom = _ <;>
    rw [odd_cross, ← neg_one_smul k (β_ (point (-t)) (point (-t))).hom,
      MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul] <;> rfl

theorem map_create {X Y : Word t S} (f : 𝟙_ _ ⟶ X ⊗ Y) (Z : Word t S) :
    (F).map (create f Z) = create (X := (F).obj X) (Y := (F).obj Y)
      ((F).map f) ((F).obj Z) := by
  obtain ⟨f⟩ := f
  rfl

theorem map_cup (x : Bool) :
    (F).map (strandPair t S x).coevaluation' ≫
      ((strandIso t x).hom ⊗ₘ (strandIso t (dualColor S x)).hom) = pointCup (-t) := by
  cases x <;>
    change (pointCup (-t) ≫ (𝟙 (point (-t)) ⊗ₘ 𝟙 (point (-t)))) ≫
      (𝟙 (point (-t)) ⊗ₘ 𝟙 (point (-t))) = _ <;>
    rw [id_tensorHom, whiskerLeft_id, Category.comp_id, Category.comp_id]

end CatLib.OrientedBrauer.Skew
