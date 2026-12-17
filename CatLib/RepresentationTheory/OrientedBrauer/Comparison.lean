/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:38:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.RepresentationTheory.OrientedBrauer.Symmetric

/-! # Comparing two evaluations on tensor words

A family compatible with the two structural maps of tensor functors
automatically commutes with associators, unitors and crossings. It is
also natural for a juxtaposition whenever it is natural for both terms.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]

/-- Objectwise comparison, before checking naturality on diagrams. -/
structure Comparison where
  iso : ∀ x, F.obj x ≅ G.obj x
  unit : ε F ≫ (iso (𝟙_ C)).hom = ε G
  tensor : ∀ x y, μ F x y ≫ (iso (x ⊗ y)).hom = ((iso x).hom ⊗ₘ (iso y).hom) ≫ μ G x y

namespace Comparison
variable {F G} (e : Comparison F G)

/-- Commutation of the comparison square at a given morphism. -/
def Natural {x y : C} (f : x ⟶ y) : Prop :=
  F.map f ≫ (e.iso y).hom = (e.iso x).hom ≫ G.map f

variable {x y z w : C}
theorem inv (i : x ≅ y) (h : e.Natural i.hom) : e.Natural i.inv := by
  unfold Natural at *
  apply (cancel_epi (F.map i.hom)).mp
  rw [← F.map_comp_assoc, i.hom_inv_id, F.map_id, Category.id_comp,
    ← Category.assoc, h, Category.assoc, ← G.map_comp, i.hom_inv_id, G.map_id, Category.comp_id]

theorem comp {f : x ⟶ y} {g : y ⟶ z} (hf : e.Natural f) (hg : e.Natural g) :
    e.Natural (f ≫ g) := by
  unfold Natural at *
  rw [F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

theorem parallel {f : x ⟶ y} {g : z ⟶ w} (hf : e.Natural f) (hg : e.Natural g) :
    e.Natural (f ⊗ₘ g) := by
  unfold Natural at *
  apply (cancel_epi (μ F x z)).mp
  rw [← μ_natural_assoc, e.tensor, ← Category.assoc (μ F x z), e.tensor, Category.assoc,
    ← μ_natural, ← Category.assoc, ← Category.assoc,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,hf,hg]

@[reassoc] theorem triple_left (x y z : C) :
    μ F x y ▷ F.obj z ≫ μ F (x ⊗ y) z ≫ (e.iso ((x ⊗ y) ⊗ z)).hom =
      (((e.iso x).hom ⊗ₘ (e.iso y).hom) ⊗ₘ (e.iso z).hom) ≫ μ G x y ▷ G.obj z ≫ μ G (x ⊗ y) z := by
  rw [e.tensor, ← tensorHom_id, ← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, e.tensor, ← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id]

@[reassoc] theorem triple_right (x y z : C) :
    F.obj x ◁ μ F y z ≫ μ F x (y ⊗ z) ≫ (e.iso (x ⊗ (y ⊗ z))).hom =
      ((e.iso x).hom ⊗ₘ ((e.iso y).hom ⊗ₘ (e.iso z).hom)) ≫ G.obj x ◁ μ G y z ≫ μ G x (y ⊗ z) := by
  rw [e.tensor, ← id_tensorHom, ← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, e.tensor, ← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id]

theorem assoc (x y z : C) : e.Natural (α_ x y z).hom := by
  unfold Natural
  apply (cancel_epi (μ F (x ⊗ y) z)).mp
  apply (cancel_epi (μ F x y ▷ F.obj z)).mp
  rw [associativity_assoc, e.triple_right, e.triple_left_assoc, associativity,
    MonoidalCategory.associator_naturality_assoc]

theorem left (x : C) : e.Natural (λ_ x).hom := by
  unfold Natural
  apply (cancel_epi (μ F (𝟙_ C) x)).mp
  apply (cancel_epi (ε F ▷ F.obj x)).mp
  rw [← left_unitality_assoc, ← Category.assoc (μ F _ _), e.tensor,
    ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, e.unit, Category.id_comp,
    Category.assoc, ε_tensorHom_comp_μ_assoc]
  simp

theorem right (x : C) : e.Natural (ρ_ x).hom := by
  unfold Natural
  apply (cancel_epi (μ F x (𝟙_ C))).mp
  apply (cancel_epi (F.obj x ◁ ε F)).mp
  rw [← right_unitality_assoc, ← Category.assoc (μ F _ _), e.tensor,
    ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, e.unit, Category.id_comp,
    Category.assoc, tensorHom_ε_comp_μ_assoc]
  simp

theorem cross [BraidedCategory C] [BraidedCategory D] {P Q : C ⥤ D} [P.Braided] [Q.Braided]
    (e : Comparison P Q) (x y : C) :
    e.Natural (β_ x y).hom := by
  unfold Natural
  apply (cancel_epi (μ P x y)).mp
  rw [Functor.LaxBraided.braided_assoc, e.tensor, ← Category.assoc (μ P x y), e.tensor,
    Category.assoc, Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]

end Comparison
end CatLib.OrientedBrauer
