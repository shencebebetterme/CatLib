/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:05:38 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMate
public import CatLib.TwoCategory.StateSum.Pivotal.MateWhisker
public import CatLib.TwoCategory.StateSum.Pivotal.WrinkleCap
public import CatLib.TwoCategory.StateSum.Pivotal.RightBending

/-! # The object mate is a local equivalence

For the trace comparison in Douglas–Reutter, Remark 2.2.12,
we need to lift arbitrary coupons on `f#`. Both ways of capping
a strand give equivalences with the hom category into the tensor
unit. They take `f#` and `f` to the same strand up to isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X A Y D : B}

/-- Move the input through the cup and straighten with the second cusp. -/
def cap_uncap (d : G.DualPair X A) (f : D ⟶ A) :
    (uncap d D).obj ((cap d D).obj f) ≅ f := by
  have i : (uncap d A).obj d.ev ≅ 𝟙 A := by
    refine eqToIso ?_ ≪≫ d.zagIso.symm
    change uncapLeg d A ≫ G.L A d.ev ≫ eqToHom (G.right_obj A) = _
    simp only [uncapLeg, Category.assoc]
    rfl
  exact (uncap_precomp d f).app d.ev ≪≫ whiskerLeftIso f i ≪≫ ρ_ f

/-- The other cap sends `f : X ⟶ Y` to `(f ⊗ D) ≫ eY`. -/
abbrev rightCap (e : G.DualPair Y D) (X : B) : (X ⟶ Y) ⥤ (G.obj X D ⟶ G.unit) :=
  (rightTensor G D).mapFunctor X Y ⋙ postcomp _ e.ev

/-- Recover a map to `Y` by inserting the cup `I ⟶ D ⊗ Y` on the right. -/
abbrev uncapRight (e : G.DualPair Y D) (X : B) : (G.obj X D ⟶ G.unit) ⥤ (X ⟶ Y) :=
  (rightTensor G Y).mapFunctor (G.obj X D) G.unit ⋙
    postcomp _ (eqToHom (G.left_obj Y)) ⋙
    precomp _ (eqToHom (G.right_obj X).symm ≫ G.L X e.coev ≫ eqToHom (G.assoc_obj X D Y).symm)

/-- Uncapping the right cap cancels the first cusp. -/
def rightCap_uncapRight (e : G.DualPair Y D) (f : X ⟶ Y) :
    (uncapRight e X).obj ((rightCap e X).obj f) ≅ f := by
  let a := eqToHom (G.right_obj X).symm
  let b := eqToHom (G.assoc_obj Y D Y).symm ≫ G.R e.ev Y ≫ eqToHom (G.left_obj Y)
  refine (show _ ≅ f ≫ G.zig e.ev e.coev from ?_) ≪≫ (f ◁ᵢ e.zigIso) ≪≫ ρ_ f
  refine eqToIso (show _ = a ≫ (G.L X e.coev ≫ G.R f (G.obj D Y)) ≫ b from ?_) ≪≫
    (a ◁ᵢ ((G.interchanger f e.coev).symm ▷ᵢ b)) ≪≫ eqToIso ?_
  · change (a ≫ G.L X e.coev ≫ eqToHom (G.assoc_obj X D Y).symm) ≫
      G.R (G.R f D ≫ e.ev) Y ≫ eqToHom (G.left_obj Y) = _
    simp only [G.R_comp, Category.assoc, b]
    rw [reassoc_of% (transport_right (G.RR f D Y) _), eqToHom_refl, Category.id_comp]
  · simp only [a, b, MonoidStructure.zig, Category.assoc]
    rw [← reassoc_of% (right_inv G f)]

open Decorated in
/-- The right cap of an unbent path recovers that path up to isomorphism. -/
theorem uncapRight_rightCap (e : G.DualPair Y D) (t : G.obj X D ⟶ G.unit) :
    Nonempty ((rightCap e X).obj ((uncapRight e X).obj t) ≅ t) := by
  let f := (rightCap e X).obj ((uncapRight e X).obj t)
  have h : plain f = plain t := by
    have h' := straightCap e (plain t)
    simp only [right_plain, seq_plain] at h'
    exact h'
  obtain ⟨i, _⟩ := Quotient.exact (s := decorationSetoid (G.obj X D) G.unit)
    (a := ⟨f,𝟙 f⟩) (b := ⟨t,𝟙 t⟩) h
  exact ⟨i⟩

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

/-- Bending the first input of a cap is an equivalence of hom categories. -/
theorem uncap_isEquivalence (lin : TensorLinear k G) (d : G.DualPair X A) (D : B) :
    (uncap d D).IsEquivalence := by
  let := lin.left_add
  let := lin.left_linear
  let := LocallyFiniteSemisimple.finite (k := k) (B := B)
  let : (uncap d D ⋙ cap d D).IsEquivalence :=
    Functor.isEquivalence_of_iso (uncap_cap d D).symm
  let : (cap d D ⋙ uncap d D).IsEquivalence :=
    SimpleClass.isEquivalence_of_simpleEquiv _ (Equiv.refl _) (fun i => cap_uncap d i.rep)
      (split_of_isAlgClosed _ k) (LocallyFiniteSemisimple.semisimple (k := k))
      (LocallyFiniteSemisimple.semisimple (k := k))
  let : (cap d D).Faithful := Functor.Faithful.of_comp _ (uncap d D)
  exact {
    faithful := Functor.Faithful.of_comp _ (cap d D)
    full := Functor.Full.of_comp_faithful _ (cap d D)
    essSurj := ⟨fun t => ⟨_, ⟨cap_uncap d t⟩⟩⟩ }

/-- Closing the output with the right dual is an equivalence. -/
theorem rightCap_isEquivalence (lin : TensorLinear k G) (e : G.DualPair Y D) (X : B) :
    (rightCap e X).IsEquivalence := by
  let := lin.right_add
  let := lin.right_linear
  let := LocallyFiniteSemisimple.finite (k := k) (B := B)
  let : (rightCap e X ⋙ uncapRight e X).IsEquivalence :=
    SimpleClass.isEquivalence_of_simpleEquiv _ (Equiv.refl _)
      (fun i => rightCap_uncapRight e i.rep)
      (split_of_isAlgClosed _ k) (LocallyFiniteSemisimple.semisimple (k := k))
      (LocallyFiniteSemisimple.semisimple (k := k))
  let : (uncapRight e X ⋙ rightCap e X).IsEquivalence :=
    SimpleClass.isEquivalence_of_simpleEquiv _ (Equiv.refl _)
      (fun i => (uncapRight_rightCap e i.rep).some)
      (split_of_isAlgClosed _ k) (LocallyFiniteSemisimple.semisimple (k := k))
      (LocallyFiniteSemisimple.semisimple (k := k))
  let : (uncapRight e X).Faithful := Functor.Faithful.of_comp _ (rightCap e X)
  exact {
    faithful := Functor.Faithful.of_comp _ (uncapRight e X)
    full := Functor.Full.of_comp_faithful _ (uncapRight e X)
    essSurj := ⟨fun t => ⟨_, uncapRight_rightCap e t⟩⟩ }

/-- The right object mate gives `Hom(X,Y) ≌ Hom(D,A)` for chosen right duals `A,D`. -/
theorem objectMate_isEquivalence (lin : TensorLinear k G) (d : G.DualPair X A)
    (e : G.DualPair Y D) : (objectMate d e).IsEquivalence := by
  let := uncap_isEquivalence k lin d D
  let := rightCap_isEquivalence k lin e X
  exact inferInstanceAs (rightCap e X ⋙ uncap d D).IsEquivalence

/-- Every coupon on object mates is the mate of a coupon. -/
theorem objectMate_full (lin : TensorLinear k G) (d : G.DualPair X A)
    (e : G.DualPair Y D) : (objectMate d e).Full :=
  (objectMate_isEquivalence k lin d e).full

end CatLib.TwoCategory.StateSum
