/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:58:42 +08:00
-/
module

public import CatLib.TwoCategory.Fusion
public import CatLib.TwoCategory.Gray.Algebra.Tensor
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence

/-! # Bending a boundary line in a Gray monoid

For `D` right dual to `X`, tensoring with `D` and inserting the cup
gives `Hom(X,Y) ≌ Hom(I,D ⊗ Y)` in the locally finite semisimple case.
The two cusp isomorphisms give the inverse on objects. Recognition on
simple objects then proves full faithfulness without any swallowtail
assumption on the cusps.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X D Y : B}
local notation "I" => G.unit

/-- Bend the source boundary up by tensoring `f` with `D` after the cup. -/
abbrev bend (d : G.DualPair X D) (Y : B) : (X ⟶ Y) ⥤ (I ⟶ G.obj D Y) :=
  (leftTensor G D).mapFunctor X Y ⋙ precomp _ d.coev

/-- Undo a bend using the opposite cap. -/
abbrev unfoldBend (d : G.DualPair X D) (Y : B) : (I ⟶ G.obj D Y) ⥤ (X ⟶ Y) :=
  (leftTensor G X).mapFunctor I (G.obj D Y) ⋙
    postcomp _ (eqToHom (G.assoc_obj X D Y).symm ≫ G.R d.ev Y ≫ eqToHom (G.left_obj Y)) ⋙
    precomp _ (eqToHom (G.right_obj X).symm)

theorem LL_inv (G : MonoidStructure B) (X D : B) {A Y : B} (f : A ⟶ Y) :
    G.L X (G.L D f) ≫ eqToHom (G.assoc_obj X D Y).symm =
      eqToHom (G.assoc_obj X D A).symm ≫ G.L (G.obj X D) f := by
  apply (cancel_mono (G.α X D Y)).mp
  rw [Category.assoc, Category.assoc, G.LL]
  simp [MonoidStructure.α]

/-- The first cusp straightens the composite on arrows with source `X`. -/
def unfold_bend (d : G.DualPair X D) (f : X ⟶ Y) :
    (unfoldBend d Y).obj ((bend d Y).obj f) ≅ f := by
  let a := eqToHom (G.right_obj X).symm ≫ G.L X d.coev ≫ eqToHom (G.assoc_obj X D X).symm
  refine (show _ ≅ G.zig d.ev d.coev ≫ f from ?_) ≪≫ (d.zigIso ▷ᵢ f) ≪≫ (λ_ f)
  refine eqToIso (show _ = a ≫ (G.L (G.obj X D) f ≫ G.R d.ev Y) ≫
      eqToHom (G.left_obj Y) from ?_) ≪≫
    (a ◁ᵢ ((G.interchanger d.ev f).symm ▷ᵢ eqToHom (G.left_obj Y))) ≪≫ eqToIso ?_
  · change (eqToHom _ ≫ G.L X (d.coev ≫ G.L D f) ≫ _) = _
    simp only [a, G.L_comp, Category.assoc]
    rw [reassoc_of% (LL_inv G X D f)]
  · simp only [a, MonoidStructure.zig, Category.assoc, G.map_left]

theorem right_inv (G : MonoidStructure B) {X Y : B} (f : X ⟶ Y) :
    f ≫ eqToHom (G.right_obj Y).symm = eqToHom (G.right_obj X).symm ≫ G.R f G.unit := by
  apply (cancel_mono (eqToHom (G.right_obj Y))).mp
  simp [G.map_right]

theorem left_inv (G : MonoidStructure B) {X Y : B} (f : X ⟶ Y) :
    eqToHom (G.left_obj X).symm ≫ G.L G.unit f = f ≫ eqToHom (G.left_obj Y).symm := by
  apply (cancel_mono (eqToHom (G.left_obj Y))).mp
  simp [G.map_left]

/-- Slide any identity transport across a commuting square of identity transports. -/
theorem transport_left {A A' Q Q' S : B} {f : A ⟶ Q} {g : A' ⟶ Q'}
    {p : A = A'} {q : Q = Q'} (e : f ≫ eqToHom q = eqToHom p ≫ g) (r : S = A') :
    eqToHom r ≫ g = eqToHom (r.trans p.symm) ≫ f ≫ eqToHom q := by
  rw [e]
  simp

/-- The second cusp straightens the composite on arrows from the vacuum. -/
def bend_unfold (d : G.DualPair X D) (t : I ⟶ G.obj D Y) :
    (bend d Y).obj ((unfoldBend d Y).obj t) ≅ t := by
  let c := eqToHom (G.left_obj I).symm
  let b := G.α D X (G.obj D Y) ≫ eqToHom (congrArg (G.obj D) (G.assoc_obj X D Y).symm) ≫
    G.L D (G.R d.ev Y) ≫ eqToHom (congrArg (G.obj D) (G.left_obj Y))
  refine (show _ ≅ t ≫ G.R (G.zag d.ev d.coev) Y from ?_) ≪≫
    (t ◁ᵢ (rightTensor G Y).map₂Iso d.zagIso.symm) ≪≫
    (t ◁ᵢ (rightTensor G Y).mapId D) ≪≫ ρ_ t
  refine eqToIso (show _ = c ≫ (G.R d.coev I ≫ G.L (G.obj D X) t) ≫ b from ?_) ≪≫
    (c ◁ᵢ (G.interchanger d.coev t ▷ᵢ b)) ≪≫ eqToIso ?_
  · change d.coev ≫ G.L D (eqToHom _ ≫ G.L X t ≫ _) = _
    simp only [G.L_comp, G.L_eq, Category.assoc, b]
    rw [reassoc_of% (G.LL D X t)]
    have key : d.coev ≫ eqToHom (congrArg (G.obj D) (G.right_obj X).symm) =
        c ≫ G.R d.coev I ≫ G.α D X I := by
      rw [← Category.assoc]
      change _ = (eqToHom (G.right_obj I).symm ≫ G.R d.coev I) ≫ _
      rw [← right_inv, Category.assoc, MonoidStructure.α, eqToHom_trans]
    rw [reassoc_of% key]
  · simp only [c, b, MonoidStructure.zag, G.R_comp, G.R_eq, Category.assoc]
    rw [reassoc_of% (left_inv G t),
      reassoc_of% (transport_left (G.RR d.coev D Y) (G.left_obj (G.obj D Y)).symm)]
    simp only [MonoidStructure.α, eqToHom_trans_assoc]
    rw [reassoc_of% (transport_left (G.RL D d.ev Y) _)]
    simp only [eqToHom_trans]

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

/-- Bending is an equivalence on entire categories of strands and coupons. -/
theorem bend_isEquivalence (lin : TensorLinear k G) (d : G.DualPair X D) (Y : B) :
    (bend d Y).IsEquivalence := by
  let := lin.left_add
  let := lin.left_linear
  let := LocallyFiniteSemisimple.finite (k := k) (B := B)
  let : (bend d Y ⋙ unfoldBend d Y).IsEquivalence :=
    SimpleClass.isEquivalence_of_simpleEquiv _ (Equiv.refl _) (fun i => unfold_bend d i.rep)
      (split_of_isAlgClosed _ k) (LocallyFiniteSemisimple.semisimple (k := k))
      (LocallyFiniteSemisimple.semisimple (k := k))
  let : (unfoldBend d Y ⋙ bend d Y).IsEquivalence :=
    SimpleClass.isEquivalence_of_simpleEquiv _ (Equiv.refl _) (fun i => bend_unfold d i.rep)
      (split_of_isAlgClosed _ k) (LocallyFiniteSemisimple.semisimple (k := k))
      (LocallyFiniteSemisimple.semisimple (k := k))
  let : (unfoldBend d Y).Faithful := Functor.Faithful.of_comp _ (bend d Y)
  exact {
    faithful := Functor.Faithful.of_comp _ (unfoldBend d Y)
    full := Functor.Full.of_comp_faithful _ (unfoldBend d Y)
    essSurj := ⟨fun t => ⟨_, ⟨bend_unfold d t⟩⟩⟩ }

end CatLib.TwoCategory.StateSum
