/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Biproducts.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
/-
Finite length and semisimplicity are invariant under equivalences of categories.
-/
public import Canon.TensorCat.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

@[expose] public section
/-! # Equivalences of categories preserve finite length and semisimplicity -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- A cokernel stays a cokernel when its middle object is replaced by an isomorphic one. -/
theorem nonempty_isColimit_cokernelCofork_of_iso {X Y Y' Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    {w : i ≫ p = 0} (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (e : Y ≅ Y')
    (w' : (i ≫ e.hom) ≫ e.inv ≫ p = 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ (e.inv ≫ p) w')) := by
  obtain ⟨hc⟩ := hp
  have key : ∀ {W : C} (g : Y' ⟶ W), (i ≫ e.hom) ≫ g = 0 → i ≫ e.hom ≫ g = 0 :=
    fun g hg => by rw [← Category.assoc]; exact hg
  refine ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => hc.desc (CokernelCofork.ofπ (e.hom ≫ g) (key g hg))) ?_ ?_⟩
  · intro W g hg
    have h1 : p ≫ hc.desc (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) = e.hom ≫ g :=
      hc.fac (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) WalkingParallelPair.one
    rw [Category.assoc, h1, e.inv_hom_id_assoc]
  · intro W g hg m hm
    refine Cofork.IsColimit.hom_ext hc ?_
    have h1 : p ≫ hc.desc (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) = e.hom ≫ g :=
      hc.fac (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) WalkingParallelPair.one
    change p ≫ m = p ≫ _
    rw [h1, ← hm, Category.assoc, e.hom_inv_id_assoc]

/-- An equivalence of categories maps objects of finite length to objects of finite length,
and so does every object isomorphic to such an image. With the identity functor this says
that finite length is invariant under isomorphism. -/
theorem HasFiniteLength.of_map_iso (F : C ⥤ D) [F.IsEquivalence] {X : C}
    (h : HasFiniteLength X) {Y : D} (e : F.obj X ≅ Y) : HasFiniteLength Y := by
  induction h generalizing Y with
  | zero X hX => exact HasFiniteLength.zero Y ((F.map_isZero hX).of_iso e.symm)
  | @step X' X Z i p w hi hp hX' hZ ih =>
    have := hi
    have := hZ
    have w' : (F.map i ≫ e.hom) ≫ e.inv ≫ F.map p = 0 := by
      rw [Category.assoc, e.hom_inv_id_assoc, ← F.map_comp, w, F.map_zero]
    obtain ⟨hc⟩ := hp
    have hc' : Nonempty (IsColimit (CokernelCofork.ofπ (F.map p)
        ((CokernelCofork.ofπ p w).map_condition F))) :=
      ⟨(CokernelCofork.ofπ p w).mapIsColimit hc F⟩
    exact HasFiniteLength.step (F.map i ≫ e.hom) (e.inv ≫ F.map p) w' inferInstance
      (nonempty_isColimit_cokernelCofork_of_iso hc' e w') (ih (Iso.refl _)) (simple_obj F Z)

end TensorCat
