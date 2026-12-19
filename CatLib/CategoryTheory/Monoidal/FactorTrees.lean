/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:30:15 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Changes of coordinates for triples of homogeneous generators -/

@[expose] public section
noncomputable section
namespace CatLib.FactorTrees
open CategoryTheory MonoidalCategory Category BraidedCategory
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z U V W M L : C}
set_option backward.isDefEq.respectTransparency false

/-- First extract the XY factor. -/
def left (a : U ⊗ M ≅ X ⊗ Y) (b : V ⊗ L ≅ M ⊗ Z) : (U ⊗ V) ⊗ L ≅ (X ⊗ Y) ⊗ Z :=
  α_ _ _ _ ≪≫ whiskerLeftIso U b ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso a Z

/-- First extract the YZ factor, moving it past X by the given central structure. -/
def right (a : U ⊗ M ≅ Y ⊗ Z) (b : V ⊗ L ≅ X ⊗ M) (s : U ⊗ X ≅ X ⊗ U) :
    (U ⊗ V) ⊗ L ≅ X ⊗ Y ⊗ Z :=
  α_ _ _ _ ≪≫ whiskerLeftIso U b ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso s M ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso X a

theorem left_swap (a : U ⊗ M ≅ X ⊗ Y) (a' : W ⊗ M ≅ Y ⊗ X) (b : V ⊗ L ≅ M ⊗ Z)
    (f : U ⟶ W) (v : X ⊗ Y ⟶ Y ⊗ X) (e : a.hom ≫ v = f ▷ M ≫ a'.hom) :
    (left a b).hom ≫ v ▷ Z = f ▷ V ▷ L ≫ (left a' b).hom := by
  simp only [left,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc]
  rw [← comp_whiskerRight,e,comp_whiskerRight,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,associator_inv_naturality_left_assoc]

theorem right_swap (a : U ⊗ M ≅ Y ⊗ Z) (a' : W ⊗ M ≅ Z ⊗ Y) (b : V ⊗ L ≅ X ⊗ M)
    (s : U ⊗ X ≅ X ⊗ U) (s' : W ⊗ X ≅ X ⊗ W)
    (f : U ⟶ W) (v : Y ⊗ Z ⟶ Z ⊗ Y) (e : a.hom ≫ v = f ▷ M ≫ a'.hom)
    (n : s.hom ≫ X ◁ f = f ▷ X ≫ s'.hom) :
    (right a b s).hom ≫ X ◁ v = f ▷ V ▷ L ≫ (right a' b s').hom := by
  simp only [right,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc]
  rw [← whiskerLeft_comp,e,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,n,comp_whiskerRight,assoc,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,associator_inv_naturality_left_assoc]

open RelativeHalfBraiding

/-- Moving the product XY across Z also moves its neutral factor U past Z. -/
theorem left_block_iff (a : U ⊗ M ≅ X ⊗ Y) (b : V ⊗ L ≅ M ⊗ Z)
    (b' : W ⊗ L ≅ Z ⊗ M) (s : U ⊗ Z ≅ Z ⊗ U)
    (p : U ⟶ U) (t : V ⟶ W)
    (u : U ⊗ Z ≅ Z ⊗ U) (v : M ⊗ Z ≅ Z ⊗ M) (w : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ (X ⊗ Y))
    (e : b.hom ≫ v.hom = t ▷ L ≫ b'.hom)
    (d : u.hom = p ▷ Z ≫ s.hom) :
    (left a b).hom ≫ w =
      (p ⊗ₘ t) ▷ L ≫ (right a b' s).hom ↔
    a.hom ▷ Z ≫ w = (crossProduct u v).hom ≫ Z ◁ a.hom := by
  conv_rhs =>
    rw [← cancel_epi (α_ U M Z).inv,← cancel_epi (U ◁ b.hom),← cancel_epi (α_ U V L).hom]
  simp only [left,right,crossProduct,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc]
  rw [Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc,e,whiskerLeft_comp,assoc,d,comp_whiskerRight,assoc,
    tensorHom_def',comp_whiskerRight,assoc,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,associator_inv_naturality_left_assoc,associator_naturality_middle_assoc]

theorem right_block_iff (a : U ⊗ M ≅ Y ⊗ Z) (b : V ⊗ L ≅ X ⊗ M)
    (b' : W ⊗ L ≅ M ⊗ X) (s : U ⊗ X ≅ X ⊗ U)
    (p : U ⟶ U) (t : V ⟶ W)
    (u : X ⊗ U ≅ U ⊗ X) (v : X ⊗ M ≅ M ⊗ X) (w : X ⊗ (Y ⊗ Z) ⟶ (Y ⊗ Z) ⊗ X)
    (e : b.hom ≫ v.hom = t ▷ L ≫ b'.hom)
    (d : s.hom ≫ u.hom = p ▷ X) :
    (right a b s).hom ≫ w =
      (p ⊗ₘ t) ▷ L ≫ (left a b').hom ↔
    X ◁ a.hom ≫ w = (crossTests u v).hom ≫ a.hom ▷ X := by
  conv_rhs =>
    rw [← cancel_epi (α_ X U M).hom,← cancel_epi (s.hom ▷ M),
      ← cancel_epi (α_ U X M).inv,← cancel_epi (U ◁ b.hom),← cancel_epi (α_ U V L).hom]
  simp only [left,right,crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc]
  rw [Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc,d,associator_naturality_left_assoc,
    Iso.inv_hom_id_assoc,whisker_exchange_assoc,← whiskerLeft_comp_assoc,e,whiskerLeft_comp,
    assoc,MonoidalCategory.tensorHom_def,comp_whiskerRight,assoc,associator_naturality_middle_assoc,
    associator_naturality_left_assoc]

section
variable [BraidedCategory C]

theorem left_block (a : U ⊗ M ≅ X ⊗ Y) (b : V ⊗ L ≅ M ⊗ Z)
    (b' : W ⊗ L ≅ Z ⊗ M) (s : U ⊗ Z ≅ Z ⊗ U)
    (p : U ⟶ U) (t : V ⟶ W) (e : b.hom ≫ (β_ M Z).hom = t ▷ L ≫ b'.hom)
    (d : (β_ U Z).hom = p ▷ Z ≫ s.hom) :
    (left a b).hom ≫ (β_ (X ⊗ Y) Z).hom =
      (p ⊗ₘ t) ▷ L ≫ (right a b' s).hom := by
  rw [left_block_iff a b b' s p t (β_ U Z) (β_ M Z) _ e d,braiding_naturality_left,
    braiding_tensor_left_hom]
  rfl

theorem right_block (a : U ⊗ M ≅ Y ⊗ Z) (b : V ⊗ L ≅ X ⊗ M)
    (b' : W ⊗ L ≅ M ⊗ X) (s : U ⊗ X ≅ X ⊗ U)
    (p : U ⟶ U) (t : V ⟶ W) (e : b.hom ≫ (β_ X M).hom = t ▷ L ≫ b'.hom)
    (d : s.hom ≫ (β_ X U).hom = p ▷ X) :
    (right a b s).hom ≫ (β_ X (Y ⊗ Z)).hom =
      (p ⊗ₘ t) ▷ L ≫ (left a b').hom := by
  rw [right_block_iff a b b' s p t (β_ X U) (β_ X M) _ e d,braiding_naturality_right,
    braiding_tensor_right_hom]
  rfl

end

/-- Transport a hexagon around a common cancellable last factor. -/
theorem descend {A B D E H I A' B' D' E' H' I' : C} [(tensorRight L).Faithful]
    (a : A ⊗ L ≅ A') (b : B ⊗ L ≅ B') (d : D ⊗ L ≅ D') (e : E ⊗ L ≅ E')
    (h : H ⊗ L ≅ H') (i : I ⊗ L ≅ I')
    {f : A ⟶ B} {g : B ⟶ D} {j : D ⟶ E} {k : E ⟶ H} {m : H ⟶ I} {n : A ⟶ I}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} {j' : D' ⟶ E'} {k' : E' ⟶ H'} {m' : H' ⟶ I'}
    {n' : A' ⟶ I'} (hex : n' = f' ≫ g' ≫ j' ≫ k' ≫ m')
    (F : a.hom ≫ f' = f ▷ L ≫ b.hom) (G : b.hom ≫ g' = g ▷ L ≫ d.hom)
    (J : d.hom ≫ j' = j ▷ L ≫ e.hom) (K : e.hom ≫ k' = k ▷ L ≫ h.hom)
    (M : h.hom ≫ m' = m ▷ L ≫ i.hom) (N : a.hom ≫ n' = n ▷ L ≫ i.hom) :
    n = f ≫ g ≫ j ≫ k ≫ m := by
  apply (tensorRight L).map_injective
  apply (cancel_mono i.hom).mp
  change n ▷ L ≫ i.hom = (f ≫ g ≫ j ≫ k ≫ m) ▷ L ≫ i.hom
  simp only [comp_whiskerRight,assoc]
  rw [← N,hex,← M,← assoc (k ▷ L),← K,assoc,← assoc (j ▷ L),← J,assoc,
    ← assoc (g ▷ L),← G,assoc,← assoc (f ▷ L),← F,assoc]

/-- Lift a factor equation to the corresponding five-step composite. -/
theorem ascend {A B D E H I A' B' D' E' H' I' : C}
    (a : A ⊗ L ≅ A') (b : B ⊗ L ≅ B') (d : D ⊗ L ≅ D') (e : E ⊗ L ≅ E')
    (h : H ⊗ L ≅ H') (i : I ⊗ L ≅ I')
    {f : A ⟶ B} {g : B ⟶ D} {j : D ⟶ E} {k : E ⟶ H} {m : H ⟶ I} {n : A ⟶ I}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} {j' : D' ⟶ E'} {k' : E' ⟶ H'} {m' : H' ⟶ I'}
    (hex : n = f ≫ g ≫ j ≫ k ≫ m)
    (F : a.hom ≫ f' = f ▷ L ≫ b.hom) (G : b.hom ≫ g' = g ▷ L ≫ d.hom)
    (J : d.hom ≫ j' = j ▷ L ≫ e.hom) (K : e.hom ≫ k' = k ▷ L ≫ h.hom)
    (M : h.hom ≫ m' = m ▷ L ≫ i.hom) :
    a.hom ≫ f' ≫ g' ≫ j' ≫ k' ≫ m' = n ▷ L ≫ i.hom := by
  simp only [hex,comp_whiskerRight,assoc]
  rw [← M,← assoc (k ▷ L),← K,assoc,← assoc (j ▷ L),← J,assoc,
    ← assoc (g ▷ L),← G,assoc,← assoc (f ▷ L),← F,assoc]

end CatLib.FactorTrees
