/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:23 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.TensorRegion

/-! # Nested and mixed closures in a Gray monoid

The two partial closures land in the endomorphisms of the identity at
the unclosed end. Closing opposite ends commutes by the Gray interchanger.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    {f : X ⟶ Y}

variable {D E : B}
local notation "I" => G.unit

/-- Contract the right pair of three tensor factors. -/
def contractRight (X : B) (g : G.obj Y E ⟶ I) : G.obj (G.obj X Y) E ⟶ X :=
  G.α X Y E ≫ G.L X g ≫ eqToHom (G.right_obj X)

/-- Contract the left pair of three tensor factors. -/
def contractLeft (f : G.obj D X ⟶ I) (Y : B) : G.obj D (G.obj X Y) ⟶ Y :=
  eqToHom (G.assoc_obj D X Y).symm ≫ G.R f Y ≫ eqToHom (G.left_obj Y)

/-- Closing disjoint pairs in opposite orders gives isomorphic paths,
with the boundary reassociated by the strict tensor law. -/
def contractIso (f : G.obj D X ⟶ I) (g : G.obj Y E ⟶ I) :
    G.R (contractLeft f Y) E ≫ g ≅
      G.α D (G.obj X Y) E ≫ G.L D (contractRight X g) ≫ f := by
  let a := eqToHom (congrArg (fun A => G.obj A E) (G.assoc_obj D X Y).symm) ≫
    G.α (G.obj D X) Y E
  refine pre a ((G.interchanger f g) ▷ᵢ eqToHom (G.left_obj I)) ?_ ?_
  · simp only [contractLeft, G.R_comp, G.R_eq, a, Category.assoc, G.map_left]
    rw [← reassoc_of% (G.RR f Y E)]
    simp only [MonoidStructure.α, eqToHom_trans_assoc]
  · simp only [contractRight, G.L_comp, G.L_eq, a, Category.assoc]
    rw [show G.map f (𝟙 I) ≫ eqToHom (G.left_obj I) =
        eqToHom (G.right_obj (G.obj D X)) ≫ f from G.map_right f]
    rw [reassoc_of% (transport_left (G.LL D X g) (congrArg (G.obj D) (G.assoc_obj X Y E)))]
    simp only [MonoidStructure.α, eqToHom_trans_assoc]

namespace Surface
variable (S : Surface G)

/-- Close just the right end of `X ⊗ Y` with the positive fold of `Y`. -/
def closeRight (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) : 𝟙 X ⟶ 𝟙 X :=
  S.planar.transfer (contractRight X (S.positive Y).ev)
    (mapRegion (rightTensor G (S.dual Y)) z)

/-- Close just the left end of `X ⊗ Y` with the negative fold of `X`. -/
def closeLeft (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) : 𝟙 Y ⟶ 𝟙 Y :=
  S.planar.transfer (contractLeft (S.negative X).ev Y)
    (mapRegion (leftTensor G (S.dual X)) z)

theorem frontCap_transfer (z : 𝟙 X ⟶ 𝟙 X) :
    S.frontCap z = S.planar.transfer (S.negative X).ev (mapRegion (leftTensor G (S.dual X)) z) := by
  unfold frontCap
  rw [(S.compatible.comp _ _).right, Ambi.comp_right, (S.left _ _).right, Ambi.map_right,
    (S.compatible.identity X).right, Ambi.identity_right]
  rfl

theorem backCap_transfer (z : 𝟙 X ⟶ 𝟙 X) :
    S.backCap z = S.planar.transfer (S.positive X).ev (mapRegion (rightTensor G (S.dual X)) z) := by
  unfold backCap
  rw [(S.compatible.comp _ _).right, Ambi.comp_right, (S.right _ _).right, Ambi.map_right,
    (S.compatible.identity X).right, Ambi.identity_right]
  rfl

/-- The mixed closure does not depend on which end is closed first.
Neither simple boundaries nor scalar extraction are needed. -/
theorem mixed (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) :
    S.frontCap (S.closeRight z) = S.backCap (S.closeLeft z) := by
  rw [frontCap_transfer, backCap_transfer, closeRight, closeLeft,
    ← Compatible.transfer_map (S.left _), ← Compatible.transfer_map (S.right _),
    ← S.compatible.transfer_comp, ← S.compatible.transfer_comp]
  erw [S.planar.transfer_iso (contractIso (S.negative X).ev (S.positive Y).ev),
    S.compatible.transfer_comp (G.α _ _ _) _]
  have h := S.compatible.tensorRegion_assoc G (𝟙 (𝟙 (S.dual X))) z (𝟙 (𝟙 (S.dual Y)))
  rw [tensorRegion_left, tensorRegion_right, tensorRegion_left, tensorRegion_right] at h
  erw [h]
  rfl

end Surface
end CatLib.TwoCategory.StateSum
