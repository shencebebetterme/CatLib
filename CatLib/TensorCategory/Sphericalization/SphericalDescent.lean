/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalExtension
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor

/-! # Tensor descent for simple lifts

A compatible choice of double-duality isomorphisms can be checked against the fusion
spaces between simple representatives. Additivity then gives compatibility on arbitrary
objects. The comparison used here is the canonical tensor comparison of double duals.
-/

@[expose] public section
open CatLib.FusionCenter

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsMultifusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts

include k in
/-- Applying an additive functor to all the maps from simples still gives a jointly
epimorphic family. -/
theorem hom_ext_from_mapped_simples (F : C ⥤ C) [F.Additive] {X Y : C}
    {f g : F.obj X ⟶ Y}
    (h : ∀ (i : SimpleClass C) (a : i.rep ⟶ X), F.map a ≫ f = F.map a ≫ g) : f = g := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k X
  let V (j : Fin n) := (v j).rep
  let t : (⨁ (F.obj ∘ V)) ≅ F.obj X := (F.mapBiproduct V).symm ≪≫ (F.mapIso e).symm
  apply (cancel_epi t.hom).mp
  apply biproduct.hom_ext'
  intro j
  have hi : biproduct.ι (F.obj ∘ V) j ≫ t.hom = F.map (biproduct.ι V j ≫ e.inv) := by
    change _ ≫ (F.mapBiproduct V).inv ≫ F.map e.inv = _
    rw [CategoryTheory.Functor.mapBiproduct_inv, ← Category.assoc, F.map_comp]
    exact biproduct.ι_desc (f := F.obj ∘ V) (fun j => F.map (biproduct.ι V j)) j =≫ _
  simpa only [← Category.assoc, hi] using h (v j) (biproduct.ι V j ≫ e.inv)

include k in
/-- To test morphisms out of X ⊗ Y, it suffices to precompose with tensors of maps
from simple representatives into X and Y. -/
theorem hom_ext_from_tensor_simples {X Y Z : C} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (i j : SimpleClass C) (a : i.rep ⟶ X) (b : j.rep ⟶ Y),
      (a ⊗ₘ b) ≫ f = (a ⊗ₘ b) ≫ g) : f = g := by
  apply hom_ext_from_mapped_simples k (tensorRight Y) (X := X)
  intro i a
  apply hom_ext_from_mapped_simples k (tensorLeft i.rep) (X := Y)
  intro j b
  change i.rep ◁ b ≫ a ▷ Y ≫ f = i.rep ◁ b ≫ a ▷ Y ≫ g
  simpa only [tensorHom_def', Category.assoc] using h i j a b

section Tensor

variable {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory k D]

/-- To check the monoidality of a natural isomorphism to the double dual in a
fusion category, it suffices to check pairs of simple representatives. -/
def pivotal_of_tensor_simples_over (p : 𝟭 D ≅ doubleDual D)
    (simpleTensor : ∀ i j : SimpleClass D, p.hom.app (i.rep ⊗ j.rep) =
      (p.hom.app i.rep ⊗ₘ p.hom.app j.rep) ≫ (doubleDualTensor i.rep j.rep).hom) :
    PivotalStructure D where
  iso := p
  tensor X Y := by
    apply hom_ext_from_tensor_simples k
    intro i j a b
    let F := doubleDual D
    have ha : a ≫ p.hom.app X = p.hom.app i.rep ≫ F.map a := p.hom.naturality a
    have hb : b ≫ p.hom.app Y = p.hom.app j.rep ≫ F.map b := p.hom.naturality b
    calc
      _ = p.hom.app (i.rep ⊗ j.rep) ≫ F.map (a ⊗ₘ b) := p.hom.naturality _
      _ = (p.hom.app i.rep ⊗ₘ p.hom.app j.rep) ≫
          (F.map a ⊗ₘ F.map b) ≫ (doubleDualTensor X Y).hom := by
        rw [simpleTensor, Category.assoc, doubleDualTensor_natural]
      _ = _ := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, ← ha, ← hb,
          ← tensorHom_comp_tensorHom, Category.assoc]

end Tensor

section Fusion

variable {D : Type*} [Category* D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D]

/-- To check the monoidality of a natural isomorphism to the double dual in a
fusion category, it suffices to check pairs of simple representatives. -/
def pivotal_of_tensor_simples (p : 𝟭 D ≅ doubleDual D)
    (simpleTensor : ∀ i j : SimpleClass D, p.hom.app (i.rep ⊗ j.rep) =
      (p.hom.app i.rep ⊗ₘ p.hom.app j.rep) ≫ (doubleDualTensor i.rep j.rep).hom) :
    PivotalStructure D :=
  pivotal_of_tensor_simples_over ℂ p simpleTensor

/-- If the selected lifts contain all channels of each tensor product of selected
simple lifts, their extension supplies an actual pivotal structure. -/
theorem pivotal_of_simple_tensor_channels
    (δ : 𝟭 D ≅ doubleDual D ⋙ doubleDual D)
    (s : ∀ i : SimpleClass D, NormalizedLift i.rep (δ.app i.rep))
    (channels : ∀ (i j l : SimpleClass D) (u : l.rep ⟶ i.rep ⊗ j.rep),
      u ≫ ((s i).1.hom ⊗ₘ (s j).1.hom) ≫ (doubleDualTensor i.rep j.rep).hom =
        (s l).1.hom ≫ (doubleDual D).map u) :
    ∃ p : PivotalStructure D, (∀ i, p.iso.hom.app i.rep = (s i).1.hom) ∧
      ∀ X, p.iso.hom.app X ≫ (doubleDual D).map (p.iso.hom.app X) = δ.hom.app X := by
  obtain ⟨p, hp, hδ⟩ := exists_natIso_doubleDual_of_lifts δ s
  have simpleTensor (i j : SimpleClass D) :
      p.hom.app (i.rep ⊗ j.rep) =
        (p.hom.app i.rep ⊗ₘ p.hom.app j.rep) ≫ (doubleDualTensor i.rep j.rep).hom := by
    apply hom_ext_from_simple ℂ
    intro l u
    calc
      _ = p.hom.app l.rep ≫ (doubleDual D).map u := p.hom.naturality u
      _ = _ := by simpa only [hp] using (channels i j l u).symm
  exact ⟨pivotal_of_tensor_simples p simpleTensor, hp, hδ⟩

end Fusion

end CatLib
