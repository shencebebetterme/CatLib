/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:56:48 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Abelian
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Crossed product multiplication on graded families (EGNO 4.15.5)

For finite G a family `G → C` presents the underlying direct sum of copies
of C. In degree t, the summand with first index g has second index g⁻¹t.
We define the bifunctor and prove (4.22) on homogeneous objects. A coherent
monoidal structure on the entire direct sum is a separate construction.
-/

@[expose] public section
noncomputable section

namespace CatLib.CrossedProduct

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoricalGroupAction
open scoped Classical ZeroObject

variable {C G : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Group G] [Finite G] [CategoricalGroupAction G C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The family concentrated in degree g with value X. -/
def single (g : G) (X : C) : G → C := fun t => if t = g then X else 0

/-- The crossed product unit is concentrated at the identity. -/
def unit (G C : Type*) [Group G] [Category* C] [Abelian C] [MonoidalCategory C] : G → C :=
  single (1 : G) (𝟙_ C)

/-- Summands contributing to the degree-t tensor product. -/
abbrev summand (X Y : G → C) (t g : G) : C := X g ⊗ (act C g).obj (Y (g⁻¹ * t))

/-- The action-twisted convolution product of G-graded families. -/
def tensor (G C : Type*) [Group G] [Finite G] [Category* C] [Abelian C]
    [MonoidalCategory C] [CategoricalGroupAction G C] :
    ((G → C) × (G → C)) ⥤ (G → C) where
  obj P t := ⨁ summand P.1 P.2 t
  map {P Q} f t := biproduct.map (f := summand P.1 P.2 t) (g := summand Q.1 Q.2 t)
    (fun g => f.1 g ⊗ₘ (act C g).map (f.2 (g⁻¹ * t)))
  map_id P := by
    funext t
    apply biproduct.hom_ext'
    intro g
    rw [biproduct.ι_map]
    change (𝟙 (P.1 g) ⊗ₘ (act C g).map (𝟙 (P.2 (g⁻¹ * t)))) ≫ _ =
      biproduct.ι (summand P.1 P.2 t) g ≫ 𝟙 _
    rw [(act C g).map_id, id_tensorHom_id, Category.id_comp, Category.comp_id]
  map_comp {P Q R} f h := by
    funext t
    apply biproduct.hom_ext'
    intro g
    rw [CategoryTheory.Pi.comp_apply, biproduct.ι_map, biproduct.ι_map_assoc, biproduct.ι_map]
    change ((f.1 g ≫ h.1 g) ⊗ₘ (act C g).map (f.2 (g⁻¹ * t) ≫ h.2 (g⁻¹ * t))) ≫ _ = _
    rw [(act C g).map_comp, ← Category.assoc, tensorHom_comp_tensorHom]

/-- A homogeneous first input reduces the sum to one summand. -/
def singleTensorIso (g : G) (X : C) (Y : G → C) (t : G) :
    (tensor G C).obj (single g X, Y) t ≅ X ⊗ (act C g).obj (Y (g⁻¹ * t)) :=
  let F := summand (single g X) Y t
  let e : ⨁ F ≅ F g := {
    hom := biproduct.π F g
    inv := biproduct.ι F g
    hom_inv_id := by
      apply biproduct.hom_ext'
      intro i
      by_cases h : i = g
      · subst i
        simp
      · have z : IsZero (F i) := by
          simp only [F, summand, single, h, ↓reduceIte]
          exact (tensorRight _).map_isZero (isZero_zero C)
        exact z.eq_of_src _ _
    inv_hom_id := biproduct.ι_π_self F g }
  e ≪≫ eqToIso (by simp [F, summand, single])

/-- EGNO (4.22). Multiplying homogeneous objects multiplies their degrees in
order and applies the first degree's action to the second object. -/
def singleTensorSingleIso (g h : G) (X Y : C) :
    (tensor G C).obj (single g X, single h Y) ≅ single (g * h) (X ⊗ (act C g).obj Y) :=
  CategoryTheory.Pi.isoMk fun t =>
    singleTensorIso g X (single h Y) t ≪≫ by
      by_cases e : t = g * h
      · subst t
        exact eqToIso (by simp [single])
      · have ne : g⁻¹ * t ≠ h := fun eq => e (inv_mul_eq_iff_eq_mul.mp eq)
        simp only [single, e, ne, ↓reduceIte]
        exact ((tensorLeft X).map_isZero ((act C g).map_isZero (isZero_zero C))).iso
          (isZero_zero C)

/-- Homogeneous associativity comparison, from the associator in C, the action
composition comparison and the tensor comparison of the first action functor. -/
def associator [MonoidalGroupAction G C] (g h : G) (X Y Z : C) :
    (X ⊗ (act C g).obj Y) ⊗ (act C (g * h)).obj Z ≅
      X ⊗ (act C g).obj (Y ⊗ (act C h).obj Z) :=
  whiskerLeftIso (X ⊗ (act C g).obj Y) ((mulIso C g h).app Z).symm ≪≫
    (α_ X ((act C g).obj Y) ((act C g).obj ((act C h).obj Z))) ≪≫
    whiskerLeftIso X (Functor.Monoidal.μIso (act C g) Y ((act C h).obj Z))

/-- Left and right unit comparisons on homogeneous objects. -/
def leftUnitor (G : Type*) [Group G] [CategoricalGroupAction G C] (X : C) :
    (𝟙_ C) ⊗ (act C (1 : G)).obj X ≅ X :=
  whiskerLeftIso (𝟙_ C) ((oneIso G C).app X) ≪≫ (λ_ X)

def rightUnitor [MonoidalGroupAction G C] (g : G) (X : C) :
    X ⊗ (act C g).obj (𝟙_ C) ≅ X :=
  whiskerLeftIso X (Functor.Monoidal.εIso (act C g)).symm ≪≫ (ρ_ X)

end CatLib.CrossedProduct
