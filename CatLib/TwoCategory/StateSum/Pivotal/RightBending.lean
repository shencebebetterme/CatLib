/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:50 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Bending

/-! # Bending to the right in a Gray monoid

The two orientations of bending both recover the same coevaluation from
identity strands. In particular the two members of a dual pair are simple
simultaneously.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X D Y : B}
local notation "I" => G.unit

/-- Bend `f : D ⟶ Y` into `coev ≫ (f ⊗ X)` using the left dual `X` of `D`. -/
abbrev rightBend (d : G.DualPair X D) (Y : B) : (D ⟶ Y) ⥤ (I ⟶ G.obj Y X) :=
  (rightTensor G X).mapFunctor D Y ⋙ precomp _ d.coev

/-- Recover the strand by tensoring with `D` and closing the two rightmost ends. -/
abbrev unfoldRightBend (d : G.DualPair X D) (Y : B) : (I ⟶ G.obj Y X) ⥤ (D ⟶ Y) :=
  (rightTensor G D).mapFunctor I (G.obj Y X) ⋙
    postcomp _ (G.α Y X D ≫ G.L Y d.ev ≫ eqToHom (G.right_obj Y)) ⋙
    precomp _ (eqToHom (G.left_obj D).symm)

/-- A cusp at `D` straightens the bent strand. -/
def unfold_rightBend (d : G.DualPair X D) (f : D ⟶ Y) :
    (unfoldRightBend d Y).obj ((rightBend d Y).obj f) ≅ f := by
  let a := eqToHom (G.left_obj D).symm ≫ G.R d.coev D ≫ G.α D X D
  refine (show _ ≅ G.zag d.ev d.coev ≫ f from ?_) ≪≫ (d.zagIso.symm ▷ᵢ f) ≪≫ (λ_ f)
  refine eqToIso (show _ = a ≫ (G.R f (G.obj X D) ≫ G.L Y d.ev) ≫
      eqToHom (G.right_obj Y) from ?_) ≪≫
    (a ◁ᵢ ((G.interchanger f d.ev) ▷ᵢ eqToHom (G.right_obj Y))) ≪≫ eqToIso ?_
  · change (eqToHom _ ≫ G.R (d.coev ≫ G.R f X) D ≫ _) = _
    simp only [a, G.R_comp, Category.assoc]
    rw [reassoc_of% (G.RR f X D)]
  · simp only [a, MonoidStructure.zag, Category.assoc, G.map_right]

/-- Slide a 1-cell across the inverse of a transport. -/
theorem transport_right {A A' Q Q' S : B} {f : A ⟶ Q} {g : A' ⟶ Q'}
    {p : A = A'} {q : Q = Q'} (e : f ≫ eqToHom q = eqToHom p ≫ g) (r : S = A) :
    eqToHom r ≫ f = eqToHom (r.trans p) ≫ g ≫ eqToHom q.symm := by
  apply (cancel_mono (eqToHom q)).mp
  simp [e]

/-- The other cusp gives the inverse comparison on strands from the unit. -/
def rightBend_unfold (d : G.DualPair X D) (t : I ⟶ G.obj Y X) :
    (rightBend d Y).obj ((unfoldRightBend d Y).obj t) ≅ t := by
  let c := eqToHom (G.left_obj I).symm
  let b := eqToHom (G.assoc_obj (G.obj Y X) D X).symm ≫
    eqToHom (congrArg (fun Z => G.obj Z X) (G.assoc_obj Y X D)) ≫
    G.R (G.L Y d.ev) X ≫ eqToHom (congrArg (fun Z => G.obj Z X) (G.right_obj Y))
  refine (show _ ≅ t ≫ G.L Y (G.zig d.ev d.coev) from ?_) ≪≫
    (t ◁ᵢ (leftTensor G Y).map₂Iso d.zigIso) ≪≫
    (t ◁ᵢ (leftTensor G Y).mapId X) ≪≫ ρ_ t
  refine eqToIso (show _ = c ≫ (G.L I d.coev ≫ G.R t (G.obj D X)) ≫ b from ?_) ≪≫
    (c ◁ᵢ ((G.interchanger t d.coev).symm ▷ᵢ b)) ≪≫ eqToIso ?_
  · change d.coev ≫ G.R (eqToHom _ ≫ G.R t D ≫ _) X = _
    simp only [c, G.R_comp, G.R_eq, Category.assoc, b]
    rw [reassoc_of% (left_inv G d.coev),
      reassoc_of% (transport_left (G.RR t D X) _)]
    simp only [eqToHom_trans_assoc]
  · simp only [c, b, MonoidStructure.zig, G.L_comp, G.L_eq, Category.assoc]
    rw [← reassoc_of% (right_inv G t),
      reassoc_of% (transport_right (G.LL Y X d.coev) _)]
    simp only [eqToHom_trans_assoc]
    rw [reassoc_of% (transport_right (G.RL Y d.ev X) _)]
    simp only [eqToHom_trans]

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

/-- Right bending is an equivalence `Hom(D,Y) ≌ Hom(I,Y ⊗ X)`. -/
theorem rightBend_isEquivalence (lin : TensorLinear k G) (d : G.DualPair X D) (Y : B) :
    (rightBend d Y).IsEquivalence := by
  let := lin.right_add
  let := lin.right_linear
  let := LocallyFiniteSemisimple.finite (k := k) (B := B)
  let : (rightBend d Y ⋙ unfoldRightBend d Y).IsEquivalence :=
    SimpleClass.isEquivalence_of_simpleEquiv _ (Equiv.refl _) (fun i => unfold_rightBend d i.rep)
      (split_of_isAlgClosed _ k) (LocallyFiniteSemisimple.semisimple (k := k))
      (LocallyFiniteSemisimple.semisimple (k := k))
  let : (unfoldRightBend d Y ⋙ rightBend d Y).IsEquivalence :=
    SimpleClass.isEquivalence_of_simpleEquiv _ (Equiv.refl _) (fun i => rightBend_unfold d i.rep)
      (split_of_isAlgClosed _ k) (LocallyFiniteSemisimple.semisimple (k := k))
      (LocallyFiniteSemisimple.semisimple (k := k))
  let : (unfoldRightBend d Y).Faithful := Functor.Faithful.of_comp _ (rightBend d Y)
  exact {
    faithful := Functor.Faithful.of_comp _ (unfoldRightBend d Y)
    full := Functor.Full.of_comp_faithful _ (unfoldRightBend d Y)
    essSurj := ⟨fun t => ⟨_, ⟨rightBend_unfold d t⟩⟩⟩ }

/-- Bending the identity of `X` gives the coevaluation. -/
theorem simple_coev_iff (lin : TensorLinear k G) (d : G.DualPair X D) :
    Simple d.coev ↔ SimpleObject X := by
  let := bend_isEquivalence k lin d X
  exact (Simple.iff_of_iso ((d.coev ◁ᵢ (leftTensor G D).mapId X) ≪≫ ρ_ d.coev)).symm.trans
    (simple_obj_iff (bend d X) (𝟙 X))

/-- Bending the identity of `D` in the opposite direction gives the same coevaluation. -/
theorem simple_coev_iff_dual (lin : TensorLinear k G) (d : G.DualPair X D) :
    Simple d.coev ↔ SimpleObject D := by
  let := rightBend_isEquivalence k lin d D
  exact (Simple.iff_of_iso ((d.coev ◁ᵢ (rightTensor G X).mapId D) ≪≫ ρ_ d.coev)).symm.trans
    (simple_obj_iff (rightBend d D) (𝟙 D))

/-- Dual objects in a Gray monoid are simple simultaneously. -/
theorem simpleObject_iff_dual (lin : TensorLinear k G) (d : G.DualPair X D) :
    SimpleObject X ↔ SimpleObject D :=
  (simple_coev_iff k lin d).symm.trans (simple_coev_iff_dual k lin d)

end CatLib.TwoCategory.StateSum
