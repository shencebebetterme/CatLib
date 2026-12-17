/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:40:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligne
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # Restriction of balancing along module functors

A right module functor `F : M → M'` restricts balanced functors by
`B'(m,n) = B(Fm,n)`. The new balancing moves from `F(m · X)` to
`F(m) · X` before applying the original balancing. Right module
functors are expressed as left module functors for the reverse tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.OplaxLeftLinear Functor.LaxLeftLinear
open scoped MonoidalRightAction MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C M M' N E : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* M']
  [Category* N] [Category* E] [MonoidalRightAction C M] [MonoidalRightAction C M'] [MonoidalLeftAction C N]
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable (F : ModuleFunctor Cᴹᵒᵖ M M') (B : BalancedBifunctor C M' N E)
local notation "J" => F.toFunctor

/-- Naturality of the right module colineator for a simultaneous pair of morphisms. -/
private theorem colineator_naturality {m m' : M} {x x' : C} (f : m ⟶ m') (g : x ⟶ x') :
    (J).map (f ⊙ᵣₘ g) ≫ δₗ J (mop x') m' = δₗ J (mop x) m ≫ ((J).map f ⊙ᵣₘ g) := by
  rw [actionHom_def, actionHom_def, Functor.map_comp, Category.assoc]
  erw [δₗ_naturality_left J g.mop m', δₗ_naturality_right_assoc J (mop x) f]
  rfl

/-- Restrict in the right module variable. -/
def pullRight : BalancedBifunctor C M N E where
  toFunctor := (J).prod (𝟭 N) ⋙ B.toFunctor
  balance m x n := B.toFunctor.mapIso ((Functor.LeftLinear.μₗIso J (mop x) m).symm.prod (Iso.refl n)) ≪≫
    B.balance ((J).obj m) x n
  naturality f g h := by
    change B.toFunctor.map ((J).map (f ⊙ᵣₘ g) ×ₘ h) ≫ B.toFunctor.map (_ ×ₘ 𝟙 _) ≫ _ =
      (B.toFunctor.map (_ ×ₘ 𝟙 _) ≫ _) ≫ B.toFunctor.map ((J).map f ×ₘ (g ⊙ₗₘ h))
    rw [Category.assoc, ← B.naturality ((J).map f) g h, ← B.toFunctor.map_comp_assoc, ← B.toFunctor.map_comp_assoc]
    congr 2
    apply CategoryTheory.Prod.hom_ext
    · exact colineator_naturality F f g
    · simp
  associativity m x y n := by
    let d (m : M) (x : C) := δₗ J (mop x) m
    have nat := B.naturality (d m x) (𝟙 y) (𝟙 n)
    rw [actionHom_id, MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id] at nat
    have w := δₗ_associativity J (mop y) (mop x) m
    change d m (x ⊗ y) ≫ (αᵣ ((J).obj m) x y).hom = (J).map (αᵣ m x y).hom ≫ d (m ⊙ᵣ x) y ≫ d m x ⊵ᵣ y at w
    change B.toFunctor.map ((J).map (αᵣ m x y).hom ×ₘ 𝟙 _) ≫
      (B.toFunctor.map (d _ y ×ₘ 𝟙 _) ≫ _) ≫ B.toFunctor.map (d m x ×ₘ 𝟙 _) ≫ _ =
      (B.toFunctor.map (d m (x ⊗ y) ×ₘ 𝟙 _) ≫ _) ≫ _
    simp only [Category.assoc]
    simp only [Functor.comp_map, Functor.prod_map, Functor.id_map]
    rw [(J).map_id]
    erw [← reassoc_of% nat, ← B.associativity ((J).obj m) x y n]
    simp only [← B.toFunctor.map_comp_assoc]
    congr 2
    apply CategoryTheory.Prod.hom_ext
    · exact w.symm
    · simp
  unit m n := by
    simp only [Functor.comp_map, Functor.prod_map, Functor.id_map]
    rw [(J).map_id]
    change (B.toFunctor.map (_ ×ₘ 𝟙 n) ≫ _) ≫ B.toFunctor.map (𝟙 _ ×ₘ (λₗ[C] n).hom) =
      B.toFunctor.map ((J).map (ρᵣ[C] m).hom ×ₘ 𝟙 n)
    rw [Category.assoc, B.unit, ← B.toFunctor.map_comp]
    apply congrArg B.toFunctor.map
    apply CategoryTheory.Prod.hom_ext
    · exact δₗ_unitality_hom J m
    · simp

/-- Restriction acts on a balanced transformation by evaluating it at `(Fm,n)`. -/
def restrictionRight : BalancedBifunctor C M' N E ⥤ BalancedBifunctor C M N E where
  obj := pullRight F
  map {B D} a := {
    hom := Functor.whiskerLeft ((J).prod (𝟭 N)) a.hom
    comm m x n := by
      change (B.toFunctor.map _ ≫ _) ≫ a.hom.app _ = a.hom.app _ ≫ D.toFunctor.map _ ≫ _
      rw [Category.assoc]
      erw [a.comm ((J).obj m) x n, ← a.hom.naturality_assoc]
      rfl }

variable (G : ModuleFunctor Cᴹᵒᵖ M' M) (h : F.comp G ≅ ModuleFunctor.id Cᴹᵒᵖ M)

/-- The triangle for a module isomorphism `GF ≅ Id`, in the colineator direction. -/
theorem composite_colineator (m : M) (x : C) :
    G.toFunctor.map (δₗ J (mop x) m) ≫ δₗ G.toFunctor (mop x) ((J).obj m) ≫
      h.hom.hom.app m ⊵ᵣ x = h.hom.hom.app (m ⊙ᵣ x) := by
  rw [← Category.assoc]
  change (δₗ (F.comp G).toFunctor (mop x) m) ≫ _ = _
  apply (cancel_epi (μₗ (F.comp G).toFunctor (mop x) m)).mp
  erw [Functor.LeftLinear.μₗ_comp_δₗ_assoc, h.hom.comm (mop x) m, ModuleFunctor.id_lineator, Category.comp_id]
  rfl

/-- If `GF ≅ Id` equivariantly, restricting along `G` and then `F`
gives back the original balanced bifunctor. -/
def pullRightCompositeIso (D : BalancedBifunctor C M N E) :
    pullRight F (pullRight G D) ≅ D := by
  let i := (ModuleFunctor.forget.mapIso h)
  apply isoMk (Functor.isoWhiskerRight (NatIso.prod i (Iso.refl (𝟭 N))) D.toFunctor)
  intro m x n
  change (D.toFunctor.map (G.toFunctor.map (δₗ J (mop x) m) ×ₘ 𝟙 n) ≫
    D.toFunctor.map (δₗ G.toFunctor (mop x) ((J).obj m) ×ₘ 𝟙 n) ≫ _) ≫
    D.toFunctor.map (h.hom.hom.app m ×ₘ 𝟙 (x ⊙ₗ n)) =
    D.toFunctor.map (h.hom.hom.app (m ⊙ᵣ x) ×ₘ 𝟙 n) ≫ _
  have w := D.naturality (h.hom.hom.app m) (𝟙 x) (𝟙 n)
  rw [actionHom_id, MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id] at w
  simp only [Category.assoc]
  erw [← w]
  simp only [← D.toFunctor.map_comp_assoc]
  congr 2
  apply CategoryTheory.Prod.hom_ext
  · exact composite_colineator F G h m x
  · simp

/-- The comparison `B(GFm,n) ≅ B(m,n)` is natural in the balanced bifunctor. -/
def restrictionCompositeIso : restrictionRight (N := N) (E := E) G ⋙ restrictionRight F ≅ 𝟭 _ :=
  NatIso.ofComponents (pullRightCompositeIso F G h) (fun {D D'} a => by
    apply Hom.ext
    ext p
    exact (a.hom.naturality (h.hom.hom.app p.1 ×ₘ 𝟙 p.2)).symm)

/-- Equivalent right module categories have equivalent categories of balanced
bifunctors into every target `E`. -/
def restrictionEquivalence (K : ModuleEquivalence Cᴹᵒᵖ M M') :
    BalancedBifunctor C M' N E ≌ BalancedBifunctor C M N E :=
  CategoryTheory.Equivalence.mk (restrictionRight K.toModuleFunctor)
    (restrictionRight K.inverse.toModuleFunctor)
    (restrictionCompositeIso K.inverse.toModuleFunctor K.toModuleFunctor K.counitIso).symm
    (restrictionCompositeIso K.toModuleFunctor K.inverse.toModuleFunctor K.unitIso.symm)

end CatLib.BalancedBifunctor
