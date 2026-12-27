/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:43:15 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Basic
public import CatLib.TensorCategory.Module.BimoduleProductComparison

/-! # Equivariance on exterior tensors

A comparison on pure tensors records the naturality and the two outer
action equations of a square of bimodule functors. A transformation
between such squares is equivariant as soon as its restriction is.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M M' M'' : FiniteBimoduleCategory.{u,v} k C D}
    {N N' N'' : FiniteBimoduleCategory.{u,v} k D E}
    {P P' P'' : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (U : BimoduleTensorProduct.{v,u} k C D E M''.carrier N''.carrier P''.carrier)
    (F : M ⟶ M') (G : N ⟶ N') (J : P ⟶ P')

local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "y" m:max n:max => S.tensor.obj.toFunctor.obj (m,n)
local notation "f₁" => F.obj.toFunctor
local notation "g₁" => G.obj.toFunctor
local notation "j₁" => J.obj.toFunctor
local notation "Fm" m:max => F.obj.toFunctor.obj m
local notation "Gn" n:max => G.obj.toFunctor.obj n

/-- A comparison between applying J to a pure pair and first applying F and G. -/
structure TensorSquare where
  app (m : M.carrier) (n : N.carrier) : (j₁).obj (x m n) ≅ y (Fm m) (Gn n)
  naturality {m m' : M.carrier} {n n' : N.carrier} (a : m ⟶ m') (b : n ⟶ n') :
    (j₁).map (T.tensor.obj.toFunctor.map (a ×ₘ b)) ≫ (app m' n').hom =
      (app m n).hom ≫ S.tensor.obj.toFunctor.map ((f₁).map a ×ₘ (g₁).map b)
  left (A : C) (m : M.carrier) (n : N.carrier) :
    μₗ j₁ A (x m n) ≫ (j₁).map (T.outer.leftIso A m n).hom ≫ (app (A ⊙ₗ m) n).hom =
      A ⊴ₗ (app m n).hom ≫ (S.outer.leftIso A (Fm m) (Gn n)).hom ≫
        S.tensor.obj.toFunctor.map (μₗ f₁ A m ×ₘ 𝟙 (Gn n))
  right (Y : E) (m : M.carrier) (n : N.carrier) :
    μₗ j₁ (mop Y) (x m n) ≫ (j₁).map (T.outer.rightIso m n Y).hom ≫ (app m (n ⊙ᵣ Y)).hom =
      (app m n).hom ⊵ᵣ Y ≫ (S.outer.rightIso (Fm m) (Gn n) Y).hom ≫
        S.tensor.obj.toFunctor.map (𝟙 (Fm m) ×ₘ μₗ g₁ (mop Y) n)

/-- Test equivariance of a transformation on a family detecting natural
transformations. The functors can have different source and target categories. -/
theorem moduleNatTrans_of_generators {A X Y I : Type*} [Category* A] [MonoidalCategory A]
    [Category* X] [Category* Y] [MonoidalLeftAction A X] [MonoidalLeftAction A Y]
    [Abelian X] [Abelian Y] [Linear k X] [Linear k Y]
    (w : I → X)
    (ext : ∀ {F H : X ⥤ Y}, rightExactLinear k X Y F → rightExactLinear k X Y H →
      ∀ {s t : F ⟶ H}, (∀ i, s.app (w i) = t.app (w i)) → s = t)
    (act : ∀ Z : A, rightExactLinear k X X (MonoidalLeftAction.actionLeft X Z))
    (act' : ∀ Z : A, rightExactLinear k Y Y (MonoidalLeftAction.actionLeft Y Z))
    {F G : X ⥤ Y} [F.LeftLinear A] [G.LeftLinear A]
    (hF : rightExactLinear k X Y F) (hG : rightExactLinear k X Y G)
    (t : F ⟶ G) (h : ∀ (Z : A) i,
      μₗ F Z (w i) ≫ t.app (Z ⊙ₗ w i) = Z ⊴ₗ t.app (w i) ≫ μₗ G Z (w i)) :
    IsModuleNatTrans A t := by
  intro Z p
  let L := MonoidalLeftAction.actionLeft X Z
  let L' := MonoidalLeftAction.actionLeft Y Z
  let a : F ⋙ L' ⟶ L ⋙ G := {
    app q := μₗ F Z q ≫ t.app (Z ⊙ₗ q)
    naturality := by
      intro q r f
      change Z ⊴ₗ F.map f ≫ _ = _ ≫ G.map (Z ⊴ₗ f)
      rw [μₗ_naturality_right_assoc, Category.assoc, t.naturality] }
  let b : F ⋙ L' ⟶ L ⋙ G := {
    app q := Z ⊴ₗ t.app q ≫ μₗ G Z q
    naturality := by
      intro q r f
      change Z ⊴ₗ F.map f ≫ _ = _ ≫ G.map (Z ⊴ₗ f)
      rw [← Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, t.naturality,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, μₗ_naturality_right, Category.assoc] }
  exact NatTrans.congr_app (ext (rightExactLinear_comp k Y hF (act' Z))
    (rightExactLinear_comp k Y (act Z) hG) (s := a) (t := b) (h Z)) p

namespace TensorSquare
variable {T S U F G J} {F' : M ⟶ M'} {G' : N ⟶ N'} {J' : P ⟶ P'}
    (d : TensorSquare T S F G J) (e : TensorSquare T S F' G' J')
    (α : F ⟶ F') (β : G ⟶ G') (t : J.obj.toFunctor ⟶ J'.obj.toFunctor)
    (h : ∀ m n, t.app (T.tensor.obj.toFunctor.obj (m,n)) ≫ (e.app m n).hom =
      (d.app m n).hom ≫ S.tensor.obj.toFunctor.map (α.hom.hom.app m ×ₘ β.hom.hom.app n))

include h in
theorem left_comm : IsModuleNatTrans C t := by
  refine moduleNatTrans_of_generators T.tensor.obj.toFunctor.obj
    T.toRelativeDeligneTensorProduct.ext_on_pairs P.leftBy P'.leftBy J.property J'.property t ?_
  rintro A ⟨m,n⟩
  apply (cancel_mono (J'.obj.toFunctor.map (T.outer.leftIso A m n).hom ≫
    (e.app (A ⊙ₗ m) n).hom)).mp
  simp only [Category.assoc]
  erw [← t.naturality_assoc, h, reassoc_of% d.left, e.left, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    h, MonoidalLeftAction.actionHomRight_comp, Category.assoc, S.outer.left_map_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg S.tensor.obj.toFunctor.map ?_))
  apply Prod.ext
  · exact α.hom.left A m
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

include h in
theorem right_comm : IsModuleNatTrans Eᴹᵒᵖ t := by
  refine moduleNatTrans_of_generators T.tensor.obj.toFunctor.obj
    T.toRelativeDeligneTensorProduct.ext_on_pairs (fun Y : Eᴹᵒᵖ => P.rightBy Y.unmop)
    (fun Y : Eᴹᵒᵖ => P'.rightBy Y.unmop) J.property J'.property t ?_
  rintro ⟨Y⟩ ⟨m,n⟩
  apply (cancel_mono (J'.obj.toFunctor.map (T.outer.rightIso m n Y).hom ≫
    (e.app m (n ⊙ᵣ Y)).hom)).mp
  simp only [Category.assoc]
  erw [← t.naturality_assoc, h, reassoc_of% d.right, e.right, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    h, MonoidalRightAction.comp_actionHomLeft, Category.assoc, S.outer.right_map_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg S.tensor.obj.toFunctor.map ?_))
  apply Prod.ext
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact β.hom.right (mop Y) n

/-- A transformation on the relative product respecting the comparisons
is automatically a transformation of bimodule functors. -/
def hom : J ⟶ J' :=
  ObjectProperty.homMk ⟨t, d.left_comm e α β t h, d.right_comm e α β t h⟩

end TensorSquare

end CatLib.FiniteBimoduleCategory

namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' M'' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' N'' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' P'' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (U : BimoduleTensorProduct.{v,u} k C D E M''.carrier N''.carrier P''.carrier)
    (F : M ⟶ M') (G : N ⟶ N') (J : P ⟶ P')

/-- A comparison of equivariant functors on semisimple bimodule categories. -/
abbrev TensorSquare := FiniteBimoduleCategory.TensorSquare
  (M := M.toFinite) (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite)
  (P := P.toFinite) (P' := P'.toFinite) T S F G J

export FiniteBimoduleCategory (moduleNatTrans_of_generators)

end CatLib.FiniteSemisimpleBimoduleCategory
