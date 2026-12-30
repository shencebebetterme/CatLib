/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

/-
Parts of this file originally appeared in CatLib.CategoryTheory.Linear.MonoidalTensorProduct.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/

public import Mathlib.CategoryTheory.Monoidal.Linear
public import CatLib.CategoryTheory.Semisimple.Biadditive
public import Mathlib.LinearAlgebra.BilinearMap

/-! # Bilinear functors of pairs

The equations for arbitrary pairs of arrows are equivalent to separate
linearity and additivity of the two partial functors, over any semiring.
-/

@[expose] public section
open CategoryTheory MonoidalCategory
namespace CatLib.LinearTensorProduct

variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Preadditive C] [Preadditive D] [Preadditive P]
    (E : C × D ⥤ P) (k : Type*) [Semiring k] [Linear k C] [Linear k D] [Linear k P]

/-- Linearity of a bifunctor in each variable, tested on pairs of arbitrary arrows. -/
structure IsBilinear : Prop extends Semisimple.IsBiadditive E where
  /-- `E` is homogeneous in the first variable. -/
  map_smul_left : ∀ {A' B' : C} {Z W : D} (c : k) (a : A' ⟶ B') (b : Z ⟶ W),
    E.map (Prod.mkHom (c • a) b) = c • E.map (Prod.mkHom a b)
  /-- `E` is homogeneous in the second variable. -/
  map_smul_right : ∀ {A' B' : C} {Z W : D} (c : k) (a : A' ⟶ B') (b : Z ⟶ W),
    E.map (Prod.mkHom a (c • b)) = c • E.map (Prod.mkHom a b)

namespace IsBilinear

variable {k} {E} (h : IsBilinear E k)

section Sections
include h

theorem additive_left (Y : D) : (Prod.sectL C Y ⋙ E).Additive :=
  ⟨fun {_ _ f g} => h.map_add_left f g (𝟙 Y)⟩

theorem additive_right (X : C) : (Prod.sectR X D ⋙ E).Additive :=
  ⟨fun {_ _ f g} => h.map_add_right (𝟙 X) f g⟩

theorem linear_left (Y : D) : (Prod.sectL C Y ⋙ E).Linear k :=
  ⟨fun {_ _} f a => h.map_smul_left a f (𝟙 Y)⟩

theorem linear_right (X : C) : (Prod.sectR X D ⋙ E).Linear k :=
  ⟨fun {_ _} f a => h.map_smul_right a (𝟙 X) f⟩

/-- Scaling both inputs scales the image by the product. -/
theorem map_smul_smul {X X' : C} {Y Y' : D} (a b : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    E.map (Prod.mkHom (a • f) (b • g)) = (a * b) • E.map (Prod.mkHom f g) := by
  rw [h.map_smul_left, h.map_smul_right, smul_smul]

/-- Formula on scalar multiples of identities in each factor. -/
theorem map_smul_id_smul_id (a b : k) (X : C) (Y : D) :
    E.map (Prod.mkHom (a • 𝟙 X) (b • 𝟙 Y)) = (a * b) • 𝟙 (E.obj (X,Y)) := by
  rw [h.map_smul_smul]
  exact congrArg _ (E.map_id (X,Y))

end Sections

variable (E) in
/-- Separate additivity and linearity imply the equations on all pairs of arrows. -/
theorem of_separate [∀ Y, (Prod.sectL C Y ⋙ E).Additive] [∀ Y, (Prod.sectL C Y ⋙ E).Linear k]
    [∀ X, (Prod.sectR X D ⋙ E).Additive] [∀ X, (Prod.sectR X D ⋙ E).Linear k] :
    IsBilinear E k := by
  have fac {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
      E.map (Prod.mkHom f g) =
        (Prod.sectL C Y ⋙ E).map f ≫ (Prod.sectR X' D ⋙ E).map g := by
    change _ = E.map (Prod.mkHom f (𝟙 _)) ≫ E.map (Prod.mkHom (𝟙 _) g)
    rw [← E.map_comp]
    simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intros <;> simp only [fac, Functor.map_add, Functor.map_smul]
  · exact Preadditive.add_comp _ _ _ _ _ _
  · exact Preadditive.comp_add _ _ _ _ _ _
  · exact Linear.smul_comp _ _ _ _ _ _
  · exact Linear.comp_smul _ _ _ _ _ _

include h in
/-- A pair of linear functors may be substituted in a bilinear functor. -/
theorem precomp {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    [Linear k A] [Linear k B] (F : A ⥤ C) [F.Additive] [F.Linear k]
    (G : B ⥤ D) [G.Additive] [G.Linear k] : IsBilinear (F.prod G ⋙ E) k where
  map_add_left f f' g := by
    change E.map (Prod.mkHom (F.map (f + f')) (G.map g)) = _
    rw [F.map_add, h.map_add_left]
    rfl
  map_add_right f g g' := by
    change E.map (Prod.mkHom (F.map f) (G.map (g + g'))) = _
    rw [G.map_add, h.map_add_right]
    rfl
  map_smul_left a f g := by
    change E.map (Prod.mkHom (F.map (a • f)) (G.map g)) = _
    rw [F.map_smul, h.map_smul_left]
    rfl
  map_smul_right a f g := by
    change E.map (Prod.mkHom (F.map f) (G.map (a • g))) = _
    rw [G.map_smul, h.map_smul_right]
    rfl

include h in
/-- Postcomposition with a linear functor preserves bilinearity. -/
theorem postcomp {A : Type*} [Category* A] [Preadditive A] [Linear k A]
    (F : P ⥤ A) [F.Additive] [F.Linear k] : IsBilinear (E ⋙ F) k where
  map_add_left _ _ _ := by rw [Functor.comp_map, h.map_add_left, F.map_add]; rfl
  map_add_right _ _ _ := by rw [Functor.comp_map, h.map_add_right, F.map_add]; rfl
  map_smul_left _ _ _ := by rw [Functor.comp_map, h.map_smul_left, F.map_smul]; rfl
  map_smul_right _ _ _ := by rw [Functor.comp_map, h.map_smul_right, F.map_smul]; rfl

/-- Tensor multiplication is bilinear on morphisms. -/
theorem tensor [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    IsBilinear (MonoidalCategory.tensor C) k where
  map_add_left _ _ _ := by simp [tensorHom_def]
  map_add_right _ _ _ := by simp [tensorHom_def]
  map_smul_left _ _ _ := by simp [tensorHom_def]
  map_smul_right _ _ _ := by simp [tensorHom_def]

/-- The induced bilinear map on two Hom modules. -/
def mapLinear₂ {R : Type*} [CommSemiring R] [Linear R C] [Linear R D] [Linear R P]
    (he : IsBilinear E R) (X X' : C) (Y Y' : D) :
    (X ⟶ X') →ₗ[R] (Y ⟶ Y') →ₗ[R] (E.obj (X,Y) ⟶ E.obj (X',Y')) :=
  LinearMap.mk₂ R (fun f g => E.map (Prod.mkHom f g)) he.map_add_left he.map_smul_left
    he.map_add_right he.map_smul_right

end IsBilinear
end CatLib.LinearTensorProduct

namespace CatLib

/-- The tensor product on morphisms as a bilinear map of Hom modules. -/
def tensorHomLinear₂ (R : Type*) [CommSemiring R]
    {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] (A B X Y : C) :
    (A ⟶ B) →ₗ[R] (X ⟶ Y) →ₗ[R] (A ⊗ X ⟶ B ⊗ Y) :=
  (LinearTensorProduct.IsBilinear.tensor (k := R) (C := C)).mapLinear₂ A B X Y

end CatLib
