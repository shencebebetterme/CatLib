/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:19:04 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Tensor
public import CatLib.TwoCategory.Gray.Algebra.Tensor

/-! # Object duals stay in the unit component

Insert the split identity of a condensate in the middle of a zigzag.
Sliding the new pair of legs around the two bends gives a composite
through the tensor unit. This argument uses both cusps of a dual pair
separately. It needs neither semisimplicity nor a pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {P Q X Y : B}

/-- Insert the identity retract of `Q` between the two arrows in
`a ≫ b`. -/
def Condensation.insert (c : Condensation P Q) (a : X ⟶ Q) (b : Q ⟶ Y) :
    Retract (a ≫ b) (a ≫ (c.g ≫ c.f) ≫ b) :=
  (Retract.ofIso (a ◁ᵢ (λ_ b).symm)).trans
    ((c.retraction.map (postcomp Q b)).map (precomp Y a))

namespace Gray.MonoidStructure
variable [Strict B] {G : MonoidStructure B}
local notation "I" => G.unit

/-- A loop retract of two independent arrows with concatenated unit
factors gives a single condensation through `I ⊗ I = I`. -/
private theorem throughUnit {Y : B} (a : Y ⟶ G.obj I I) (b : G.obj I I ⟶ Y)
    (r : Retract (𝟙 Y) (a ≫ b)) : Nonempty (Condensation I Y) := by
  have h : Nonempty (Condensation (G.obj I I) Y) := ⟨⟨b,a,r⟩⟩
  rwa [show G.obj I I = I from G.left_obj _] at h

/-- Slide the middle arrow in the reverse reassociation direction. -/
theorem RL_inv (G : MonoidStructure B) (A : B) (f : X ⟶ Y) (Z : B) :
    eqToHom (G.assoc_obj A X Z).symm ≫ G.R (G.L A f) Z =
      G.L A (G.R f Z) ≫ eqToHom (G.assoc_obj A Y Z).symm := by
  apply (cancel_mono (G.α A Y Z)).mp
  rw [Category.assoc, Category.assoc, G.RL]
  simp [α]

namespace DualPair
variable (d : G.DualPair X Y)
include d

/-- The right dual of a condensate of the unit is a condensate of
the unit. Insert the two legs into `YXY`. -/
theorem right_condenses (c : Condensation I X) : Nonempty (Condensation I Y) := by
  let a := eqToHom (G.left_obj Y).symm ≫ G.R d.coev Y
  let b := G.α Y X Y ≫ G.L Y d.ev ≫ eqToHom (G.right_obj Y)
  let m := (c.map (G.tensoringLeft Y).toPseudofunctor).map
    (G.tensoringRight Y).toPseudofunctor
  let r : Retract (𝟙 Y) (a ≫ (m.g ≫ m.f) ≫ b) :=
    (Retract.ofIso (d.zagIso ≪≫ eqToIso (by simp only [zag,a,b,α,Category.assoc]))).trans
      (m.insert a b)
  let s := eqToHom (G.left_obj Y).symm ≫ G.R c.f Y ≫ d.ev
  let t := d.coev ≫ G.L Y c.g ≫ eqToHom (G.right_obj Y)
  have e : a ≫ (m.g ≫ m.f) ≫ b =
      eqToHom (G.left_obj Y).symm ≫ (G.R t Y ≫ G.L Y s) ≫ eqToHom (G.right_obj Y) := by
    change a ≫ (G.R (G.L Y c.g) Y ≫ G.R (G.L Y c.f) Y) ≫ b = _
    simp only [a,b,s,t,G.R_comp,G.L_comp,G.R_eq,G.L_eq,Category.assoc]
    rw [reassoc_of% (G.RL Y c.f Y)]
    simp only [α,← Category.assoc (eqToHom _) (eqToHom _),eqToHom_trans]
  rw [e] at r
  refine throughUnit (G := G) (eqToHom (G.left_obj Y).symm ≫ G.L I s)
    (G.R t I ≫ eqToHom (G.right_obj Y)) (r.trans (Retract.ofIso ?_))
  exact (eqToHom (G.left_obj Y).symm ◁ᵢ (G.interchanger t s ▷ᵢ eqToHom (G.right_obj Y))) ≪≫
    eqToIso (by simp only [Category.assoc])

/-- The left dual stays in the same component by the other zigzag. -/
theorem left_condenses (c : Condensation I Y) : Nonempty (Condensation I X) := by
  let a := eqToHom (G.right_obj X).symm ≫ G.L X d.coev ≫ eqToHom (G.assoc_obj X Y X).symm
  let b := G.R d.ev X ≫ eqToHom (G.left_obj X)
  let m := (c.map (G.tensoringLeft X).toPseudofunctor).map
    (G.tensoringRight X).toPseudofunctor
  let r : Retract (𝟙 X) (a ≫ (m.g ≫ m.f) ≫ b) :=
    (Retract.ofIso (d.zigIso.symm ≪≫ eqToIso (by simp only [zig,a,b,Category.assoc]))).trans
      (m.insert a b)
  let s := eqToHom (G.right_obj X).symm ≫ G.L X c.f ≫ d.ev
  let t := d.coev ≫ G.R c.g X ≫ eqToHom (G.left_obj X)
  have e : a ≫ (m.g ≫ m.f) ≫ b =
      eqToHom (G.right_obj X).symm ≫ (G.L X t ≫ G.R s X) ≫ eqToHom (G.left_obj X) := by
    change a ≫ (G.R (G.L X c.g) X ≫ G.R (G.L X c.f) X) ≫ b = _
    simp only [a,b,s,t,G.R_comp,G.L_comp,G.R_eq,G.L_eq,Category.assoc]
    rw [reassoc_of% (G.RL_inv X c.g X)]
    simp only [← Category.assoc (eqToHom _) (eqToHom _),eqToHom_trans]
  rw [e] at r
  refine throughUnit (G := G) (eqToHom (G.right_obj X).symm ≫ G.R s I)
    (G.L I t ≫ eqToHom (G.left_obj X)) (r.trans (Retract.ofIso ?_))
  exact (eqToHom (G.right_obj X).symm ◁ᵢ ((G.interchanger s t).symm ▷ᵢ eqToHom (G.left_obj X))) ≪≫
    eqToIso (by simp only [Category.assoc])

end DualPair
end Gray.MonoidStructure
end CatLib.TwoCategory
