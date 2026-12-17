/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:56:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctors

/-!
# Checking lineator coherence along a module functor

For `F : P ⥤ X` and `G : P ⥤ Y` module functors, let `J : X ⥤ Y`
have proposed natural lineators. A comparison `F ⋙ J ≅ G` commuting
with those lineators forces the unit and tensor diagrams for `J` at
every object `F(p)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SliceLineator
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C P X Y : Type*} [Category* C] [MonoidalCategory C] [Category* P] [Category* X] [Category* Y]
    [MonoidalLeftAction C P] [MonoidalLeftAction C X] [MonoidalLeftAction C Y]
    (F : P ⥤ X) (G : P ⥤ Y) [F.LeftLinear C] [G.LeftLinear C]
    (J : X ⥤ Y) (i : F ⋙ J ≅ G)
    (a : ∀ A : C, J ⋙ actionLeft Y A ≅ actionLeft X A ⋙ J)
    (r : ∀ A p, (a A).hom.app (F.obj p) ≫ J.map (μₗ F A p) ≫ i.hom.app (A ⊙ₗ p) =
      A ⊴ₗ i.hom.app p ≫ μₗ G A p)

include r

theorem naturality {A B : C} (f : A ⟶ B) (p : P) :
    f ⊵ₗ J.obj (F.obj p) ≫ (a B).hom.app (F.obj p) =
      (a A).hom.app (F.obj p) ≫ J.map (f ⊵ₗ F.obj p) := by
  apply (cancel_mono (J.map (μₗ F B p) ≫ i.hom.app (B ⊙ₗ p))).mp
  have h : J.map (F.map (f ⊵ₗ p)) ≫ i.hom.app (B ⊙ₗ p) =
      i.hom.app (A ⊙ₗ p) ≫ G.map (f ⊵ₗ p) := i.hom.naturality _
  erw [Category.assoc, Category.assoc, r, ← Functor.map_comp_assoc J, μₗ_naturality_left,
    J.map_comp, Category.assoc, h, reassoc_of% r, ← action_exchange_assoc,
    μₗ_naturality_left]

theorem unit (p : P) :
    (λₗ[C] (J.obj (F.obj p))).hom =
      (a (𝟙_ C)).hom.app (F.obj p) ≫ J.map (λₗ[C] (F.obj p)).hom := by
  apply (cancel_mono (i.hom.app p)).mp
  have h : J.map (F.map (λₗ[C] p).hom) ≫ i.hom.app p =
      i.hom.app ((𝟙_ C) ⊙ₗ p) ≫ G.map (λₗ[C] p).hom := i.hom.naturality _
  erw [Category.assoc, μₗ_unitality F, J.map_comp, Category.assoc, h, reassoc_of% r,
    ← μₗ_unitality G, actionUnitIso_hom_naturality]

theorem associativity (A B : C) (p : P) :
    (a (A ⊗ B)).hom.app (F.obj p) ≫ J.map (αₗ A B (F.obj p)).hom =
      (αₗ A B (J.obj (F.obj p))).hom ≫ A ⊴ₗ (a B).hom.app (F.obj p) ≫
        (a A).hom.app (B ⊙ₗ F.obj p) := by
  apply (cancel_mono (J.map (A ⊴ₗ μₗ F B p) ≫ J.map (μₗ F A (B ⊙ₗ p)) ≫
    i.hom.app (A ⊙ₗ B ⊙ₗ p))).mp
  have h : J.map (F.map (αₗ A B p).hom) ≫ i.hom.app (A ⊙ₗ B ⊙ₗ p) =
      i.hom.app ((A ⊗ B) ⊙ₗ p) ≫ G.map (αₗ A B p).hom := i.hom.naturality _
  have t : A ⊴ₗ J.map (μₗ F B p) ≫ (a A).hom.app (F.obj (B ⊙ₗ p)) =
      (a A).hom.app (B ⊙ₗ F.obj p) ≫ J.map (A ⊴ₗ μₗ F B p) :=
    (a A).hom.naturality _
  have s : (A ⊗ B) ⊴ₗ i.hom.app p ≫ (αₗ A B (G.obj p)).hom =
      (αₗ A B (J.obj (F.obj p))).hom ≫ A ⊴ₗ B ⊴ₗ i.hom.app p := by
    simp
  simp only [Category.assoc]
  conv_lhs =>
    rw [← Functor.map_comp_assoc J, ← Functor.map_comp_assoc J, Category.assoc (αₗ A B (F.obj p)).hom, ← μₗ_associativity, J.map_comp,
      Category.assoc, h, reassoc_of% r, μₗ_associativity, reassoc_of% s]
  erw [← reassoc_of% t, r A, ← actionHomRight_comp_assoc A (J.map (μₗ F B p)),
    ← actionHomRight_comp_assoc A ((a B).hom.app (F.obj p)), r B, actionHomRight_comp, Category.assoc]

end CatLib.SliceLineator
