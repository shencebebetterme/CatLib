/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:39:36 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Resolution

/-! # Braid intertwiners after two tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D]
  {F : A ⥤ D} [F.Monoidal] {G : B ⥤ D} [G.Monoidal]
  {X X' X'' : A} {Y Y' Y'' : B}

/-- Tensor two maps between functor values using both monoidal structures. -/
def pairMap (u : F.obj X ⟶ G.obj Y) (v : F.obj X' ⟶ G.obj Y') :
    F.obj (X ⊗ X') ⟶ G.obj (Y ⊗ Y') :=
  δ F _ _ ≫ (u ⊗ₘ v) ≫ μ G _ _

@[reassoc] theorem pairMap_assoc (u : F.obj X ⟶ G.obj Y)
    (v : F.obj X' ⟶ G.obj Y') (w : F.obj X'' ⟶ G.obj Y'') :
    F.map (α_ X X' X'').hom ≫ pairMap u (pairMap v w) =
      pairMap (pairMap u v) w ≫ G.map (α_ Y Y' Y'').hom := by
  have left : u ⊗ₘ pairMap v w =
      F.obj X ◁ δ F _ _ ≫ (u ⊗ₘ (v ⊗ₘ w)) ≫ G.obj Y ◁ μ G _ _ := by
    rw [← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.comp_id,Category.id_comp]
    rfl
  have right : pairMap u v ⊗ₘ w =
      δ F _ _ ▷ F.obj X'' ≫ ((u ⊗ₘ v) ⊗ₘ w) ≫ μ G _ _ ▷ G.obj Y'' := by
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.comp_id,Category.id_comp]
    rfl
  change F.map _ ≫ δ F _ _ ≫ (u ⊗ₘ pairMap v w) ≫ μ G _ _ =
    (δ F _ _ ≫ (pairMap u v ⊗ₘ w) ≫ μ G _ _) ≫ G.map _
  rw [left,right]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc,Functor.LaxMonoidal.associativity,
    associator_naturality_assoc]


theorem pairMap_natural (u : F.obj X ⟶ G.obj Y) (v : F.obj X' ⟶ G.obj Y')
    {f : X ⟶ X} {g : Y ⟶ Y} {f' : X' ⟶ X'} {g' : Y' ⟶ Y'}
    (h : F.map f ≫ u = u ≫ G.map g) (h' : F.map f' ≫ v = v ≫ G.map g') :
    F.map (f ⊗ₘ f') ≫ pairMap u v = pairMap u v ≫ G.map (g ⊗ₘ g') := by
  unfold pairMap
  rw [← δ_natural_assoc,Category.assoc,Category.assoc,← μ_natural,← Category.assoc (F.map f ⊗ₘ F.map f'),
    tensorHom_comp_tensorHom,h,h',← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

variable [BraidedCategory A] [BraidedCategory B]
open ArtinBraid

theorem last_pairMap (u : F.obj X ⟶ G.obj Y) (v : F.obj X' ⟶ G.obj Y')
    (h : F.map (β_ X X).hom ≫ pairMap u u = pairMap u u ≫ G.map (β_ Y Y).hom) :
    F.map (lastCrossing X X').hom ≫ pairMap (pairMap v u) u =
      pairMap (pairMap v u) u ≫ G.map (lastCrossing Y Y').hom := by
  have a := pairMap_assoc v u u
  have b : F.map (α_ X' X X).inv ≫ pairMap (pairMap v u) u =
      pairMap v (pairMap u u) ≫ G.map (α_ Y' Y Y).inv := by
    apply (cancel_epi (F.map (α_ X' X X).hom)).mp
    rw [← Category.assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,Category.id_comp,
      ← Category.assoc,a,Category.assoc,← G.map_comp,Iso.hom_inv_id,G.map_id,Category.comp_id]
  have m := pairMap_natural v (pairMap u u) (f := 𝟙 X') (g := 𝟙 Y') (by simp) h
  rw [id_tensorHom,id_tensorHom] at m
  simp only [lastCrossing,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,
    Functor.map_comp,Category.assoc,b]
  rw [← Category.assoc (F.map (_ ◁ _)),m,Category.assoc,← Category.assoc,a,Category.assoc]

def pairedPower (u : F.obj X ⟶ G.obj Y) :
    ∀ n, F.obj (tensorPower X n) ⟶ G.obj (tensorPower Y n)
  | 0 => η F ≫ ε G
  | n+1 => pairMap (pairedPower u n) u

theorem pair_crossing (u : F.obj X ⟶ G.obj Y)
    (h : F.map (β_ X X).hom ≫ pairMap u u = pairMap u u ≫ G.map (β_ Y Y).hom)
    (n i : ℕ) (hi : i+1 < n) :
    F.map (crossing X (𝟙_ A) n i).hom ≫ pairedPower u n =
      pairedPower u n ≫ G.map (crossing Y (𝟙_ B) n i).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | succ i =>
      have a := pairMap_natural (pairedPower u n) u (ih i (by omega))
        (f' := 𝟙 X) (g' := 𝟙 Y) (by simp)
      rw [tensorHom_id,tensorHom_id] at a
      exact a
    | zero =>
      cases n with
      | zero => omega
      | succ n => exact last_pairMap u (pairedPower u n) h

theorem pair_rep (u : F.obj X ⟶ G.obj Y)
    (h : F.map (β_ X X).hom ≫ pairMap u u = pairMap u u ≫ G.map (β_ Y Y).hom)
    {n : ℕ} (b : GroupOn n) :
    F.map (rep X n b).asIso.hom ≫ pairedPower u n =
      pairedPower u n ≫ G.map (rep Y n b).asIso.hom := by
  have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator, PresentedGroup.closure_range_of]; trivial
  induction hb using Subgroup.closure_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    rw [rep,rep,action_generator,action_generator]
    exact pair_crossing u h n i (by omega)
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul,map_mul,Aut.mul_asIso,Aut.mul_asIso,Iso.trans_hom,Iso.trans_hom,
      F.map_comp,G.map_comp,Category.assoc,ha,← Category.assoc,hb,Category.assoc]
  | inv a _ ha =>
    apply (cancel_epi (F.map (rep X n a).asIso.hom)).mp
    rw [map_inv,map_inv,Aut.inv_asIso,Aut.inv_asIso,Iso.symm_hom,Iso.symm_hom,
      ← Category.assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,Category.id_comp,
      ← Category.assoc,ha,Category.assoc,← G.map_comp,Iso.hom_inv_id,G.map_id,Category.comp_id]

end CatLib.DiagonalBraid
