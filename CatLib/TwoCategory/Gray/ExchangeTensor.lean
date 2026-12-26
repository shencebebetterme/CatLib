/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:14:01 +08:00
-/
module

public import CatLib.TwoCategory.Gray.TripleSquare

/-! # Exchange in a triple tensor product

Apply the equality of the two tensor pseudofunctors to a square supported
on two of the three factors. Cubicality makes either the inner or the
outer compositors identities in each parenthesization.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.MonoidStructure
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)
    {A A' X X' Y Y' : B}

private theorem paths (f : A ⟶ A') (g : X ⟶ X') :
    (show (A,X) ⟶ (A,X') from (𝟙 A,g)) ≫ (show (A,X') ⟶ (A',X') from (f,𝟙 X')) =
    (show (A,X) ⟶ (A',X) from (f,𝟙 X)) ≫ (show (A',X) ⟶ (A',X') from (𝟙 A',g)) := by
  apply _root_.Prod.ext <;> simp

private theorem square_eq (f : A ⟶ A') (g : X ⟶ X') :
    mapSquare G.tensor (paths f g) = (G.interchanger f g).inv := by
  simp only [mapSquare, interchanger, Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc]

private theorem left_map (A : B) (t : A ⟶ A) (e : t = 𝟙 A) {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq (G.tensor.map₂ (a := (A,X)) (b := (A,Y)) (f := (t,f)) (g := (t,g)) (𝟙 t ×ₘ α))
      ((G.leftAction A X Y).map α) := by
  subst t
  rfl

private theorem right_map (A : B) (t : A ⟶ A) (e : t = 𝟙 A) {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq (G.tensor.map₂ (a := (X,A)) (b := (Y,A)) (f := (f,t)) (g := (g,t)) (α ×ₘ 𝟙 t))
      ((G.rightAction A X Y).map α) := by
  subst t
  rfl

/-- Tensoring an exchange on the left gives the exchange of the tensored strand. -/
theorem interchanger_tensorLeft (A : B) (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq (G.interchanger (G.L A f) g).inv
      ((G.leftAction A (G.obj X Y) (G.obj X' Y')).map (G.interchanger f g).inv) := by
  let r : ((A,X),Y) ⟶ ((A,X),Y') := ((𝟙 A,𝟙 X),g)
  let s : ((A,X),Y') ⟶ ((A,X'),Y') := ((𝟙 A,f),𝟙 Y')
  let t : ((A,X),Y) ⟶ ((A,X'),Y) := ((𝟙 A,f),𝟙 Y)
  let u : ((A,X'),Y) ⟶ ((A,X'),Y') := ((𝟙 A,𝟙 X'),g)
  have p : r ≫ s = t ≫ u := by
    apply _root_.Prod.ext
    · apply _root_.Prod.ext <;> simp [r,s,t,u]
    · simp [r,s,t,u]
  have l := mapSquare_comp_of_inner G.firstTwo G.tensor p
    (G.firstTwo_isIdentity r s (G.cubical.fst (𝟙 X) (𝟙 A) f))
    (G.firstTwo_isIdentity t u (G.cubical.fst f (𝟙 A) (𝟙 X')))
    (congrArg (fun x => (x,g)) (G.map_id_id A X)) rfl rfl
    (congrArg (fun x => (x,g)) (G.map_id_id A X')) (paths (G.L A f) g)
  have h := mapSquare_comp_of_outer G.lastTwo G.tensor p
    (G.cubical.fst (G.L X g) (𝟙 A) (G.R f Y'))
    (G.cubical.fst (G.R f Y) (𝟙 A) (G.L X' g))
  rw [G.lastTwo_square p] at h
  rw [← G.square_eq (G.L A f) g, ← G.square_eq f g]
  exact l.symm.trans ((mapSquare_congr G.assoc p).trans (h.trans
    (G.left_map A _ (Strict.id_comp (𝟙 A)) (mapSquare G.tensor (paths f g)))))

/-- Rebracketing moves the middle object from one strand to the other. -/
theorem interchanger_tensorRight_tensorLeft (X : B) (f : A ⟶ A') (g : Y ⟶ Y') :
    HEq (G.interchanger (G.R f X) g).inv (G.interchanger f (G.L X g)).inv := by
  let r : ((A,X),Y) ⟶ ((A,X),Y') := ((𝟙 A,𝟙 X),g)
  let s : ((A,X),Y') ⟶ ((A',X),Y') := ((f,𝟙 X),𝟙 Y')
  let t : ((A,X),Y) ⟶ ((A',X),Y) := ((f,𝟙 X),𝟙 Y)
  let u : ((A',X),Y) ⟶ ((A',X),Y') := ((𝟙 A',𝟙 X),g)
  have p : r ≫ s = t ≫ u := by
    apply _root_.Prod.ext
    · apply _root_.Prod.ext <;> simp [r,s,t,u]
    · simp [r,s,t,u]
  have l := mapSquare_comp_of_inner G.firstTwo G.tensor p
    (G.firstTwo_isIdentity r s (G.cubical.snd (𝟙 A) (𝟙 X) f))
    (G.firstTwo_isIdentity t u (G.cubical.snd f (𝟙 X) (𝟙 A')))
    (congrArg (fun x => (x,g)) (G.map_id_id A X)) rfl rfl
    (congrArg (fun x => (x,g)) (G.map_id_id A' X)) (paths (G.R f X) g)
  have h := mapSquare_comp_of_inner G.lastTwo G.tensor p
    (G.lastTwo_isIdentity r s (G.cubical.fst g (𝟙 X) (𝟙 Y')))
    (G.lastTwo_isIdentity t u (G.cubical.fst (𝟙 Y) (𝟙 X) g))
    rfl (congrArg (fun y => (f,y)) (G.map_id_id X Y'))
    (congrArg (fun y => (f,y)) (G.map_id_id X Y)) rfl (paths f (G.L X g))
  rw [← G.square_eq (G.R f X) g, ← G.square_eq f (G.L X g)]
  exact l.symm.trans ((mapSquare_congr G.assoc p).trans h)

/-- Tensoring an exchange on the right gives the exchange of the tensored strand. -/
theorem interchanger_tensorRight (Y : B) (f : A ⟶ A') (g : X ⟶ X') :
    HEq (G.interchanger f (G.R g Y)).inv
      ((G.rightAction Y (G.obj A X) (G.obj A' X')).map (G.interchanger f g).inv) := by
  let r : ((A,X),Y) ⟶ ((A,X'),Y) := ((𝟙 A,g),𝟙 Y)
  let s : ((A,X'),Y) ⟶ ((A',X'),Y) := ((f,𝟙 X'),𝟙 Y)
  let t : ((A,X),Y) ⟶ ((A',X),Y) := ((f,𝟙 X),𝟙 Y)
  let u : ((A',X),Y) ⟶ ((A',X'),Y) := ((𝟙 A',g),𝟙 Y)
  have p : r ≫ s = t ≫ u := by
    apply _root_.Prod.ext
    · apply _root_.Prod.ext <;> simp [r,s,t,u]
    · rfl
  have h := mapSquare_comp_of_inner G.lastTwo G.tensor p
    (G.lastTwo_isIdentity r s (G.cubical.snd g (𝟙 Y) (𝟙 X')))
    (G.lastTwo_isIdentity t u (G.cubical.snd (𝟙 X) (𝟙 Y) g))
    rfl (congrArg (fun y => (f,y)) (G.map_id_id X' Y))
    (congrArg (fun y => (f,y)) (G.map_id_id X Y)) rfl (paths f (G.R g Y))
  have l := mapSquare_comp_of_outer G.firstTwo G.tensor p
    (G.cubical.snd (G.L A g) (𝟙 Y) (G.R f X'))
    (G.cubical.snd (G.R f X) (𝟙 Y) (G.L A' g))
  rw [G.firstTwo_square p] at l
  rw [← G.square_eq f (G.R g Y), ← G.square_eq f g]
  exact h.symm.trans ((mapSquare_congr G.assoc.symm p).trans (l.trans
    (G.right_map Y _ (Strict.id_comp (𝟙 Y)) (mapSquare G.tensor (paths f g)))))

end CatLib.TwoCategory.Gray.MonoidStructure
