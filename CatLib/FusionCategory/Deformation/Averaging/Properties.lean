/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Ocneanu.Averaging.
-/
module
/-
The averaging homotopy for the third Davydov-Yetter cohomology.
-/
public import CatLib.TensorCategory.Pivotal.Linear.Properties
public import CatLib.FusionCategory.Deformation.Averaging
public import CatLib.FusionCategory.Deformation.KeyLemma.Properties
public import CatLib.TensorCategory.PivotalDim.Properties

@[expose] public section
/-! # Averaging over a frame of simple objects with two-sided duals -/

namespace CatLib.TensorCategory.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

section Fam

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : Change C)

/-- The family `U ↦ α⁻¹ ≫ a U X Y` of endomorphisms of `U ⊗ (X ⊗ Y)` attached to a change of
the associator. -/
def Change.fam (X Y U : C) : U ⊗ (X ⊗ Y) ⟶ U ⊗ (X ⊗ Y) :=
  (α_ U X Y).inv ≫ c.a U X Y

/-- The family attached to a change of the associator is natural in the first factor. -/
theorem Change.fam_naturality (X Y : C) {U U' : C} (g : U ⟶ U') :
    g ▷ (X ⊗ Y) ≫ c.fam X Y U' = c.fam X Y U ≫ g ▷ (X ⊗ Y) := by
  have h := c.a_naturality g (𝟙 X) (𝟙 Y)
  simp only [tensorHom_id, id_whiskerRight] at h
  rw [Change.fam, Change.fam, associator_inv_naturality_left_assoc, h, Category.assoc]

/-- The family attached to a change of the associator is natural in the last two factors. -/
theorem Change.whiskerLeft_comp_fam (U : C) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    U ◁ (f ⊗ₘ g) ≫ c.fam X' Y' U = c.fam X Y U ≫ U ◁ (f ⊗ₘ g) := by
  have h := c.a_naturality (𝟙 U) f g
  rw [Change.fam, Change.fam, ← id_tensorHom, associator_inv_naturality_assoc, h, Category.assoc]

end Fam

namespace AveragingData

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

omit [MonoidalLinear k C] in
/-- The weighted partial trace is additive. -/
theorem avg_add {B B' : C} (s t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') :
    d.avg (fun U => s U + t U) = d.avg s + d.avg t := by
  simp only [avg, Pivotal.leftPartialTrace_add, smul_add, Finset.sum_add_distrib]

/-- **Averaging theorem.**  For a change `c` of the constraints satisfying
the linearised pentagon identity, the weighted partial traces
`m X Y = ∑ i, w i • ptr_{S i} (α⁻¹ ≫ a (S i) X Y)` form a natural family with
`m X Y ▷ Z ≫ α + m (X ⊗ Y) Z ≫ α + ζ ≫ a X Y Z = α ≫ X ◁ m Y Z + α ≫ m X (Y ⊗ Z)`. -/
theorem exists_primitive (c : Change C)
    (hc : ∀ W X Y Z : C,
      c.a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
        (α_ W X Y).hom ▷ Z ≫ c.a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
        (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ c.a X Y Z =
      c.a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom + (α_ (W ⊗ X) Y Z).hom ≫ c.a W X (Y ⊗ Z)) :
    ∃ m : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y,
      (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
        (f ⊗ₘ g) ≫ m Y₁ Y₂ = m X₁ X₂ ≫ (f ⊗ₘ g)) ∧
      ∀ X Y Z : C,
        m X Y ▷ Z ≫ (α_ X Y Z).hom + m (X ⊗ Y) Z ≫ (α_ X Y Z).hom +
            d.zeta ((X ⊗ Y) ⊗ Z) ≫ c.a X Y Z =
          (α_ X Y Z).hom ≫ X ◁ m Y Z + (α_ X Y Z).hom ≫ m X (Y ⊗ Z) := by
  refine ⟨fun X Y => d.avg (c.fam X Y), fun {X₁ X₂ Y₁ Y₂} f g => ?_, fun X Y Z => ?_⟩
  · rw [← d.avg_comp_left, ← d.avg_comp_right]
    congr 1
    funext U
    exact c.whiskerLeft_comp_fam U f g
  · -- the five terms are the weighted partial traces of the five terms of the linearised
    -- pentagon at `(U, X, Y, Z)`, precomposed with `α⁻¹ ≫ α⁻¹ ▷ Z`
    have hp : ∀ U : C, (α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z =
        U ◁ (α_ X Y Z).hom ≫ (α_ U X (Y ⊗ Z)).inv ≫ (α_ (U ⊗ X) Y Z).inv := fun U => by
      rw [← pentagon_inv]; simp
    have h1 : d.avg (c.fam X Y) ▷ Z ≫ (α_ X Y Z).hom =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          c.a U X Y ▷ Z ≫ (α_ U (X ⊗ Y) Z).hom ≫ U ◁ (α_ X Y Z).hom) := by
      rw [← d.avg_whiskerRight, ← d.avg_comp_right]
      congr 1
      funext U
      simp [Change.fam]
    have h2 : d.avg (c.fam (X ⊗ Y) Z) ≫ (α_ X Y Z).hom =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          (α_ U X Y).hom ▷ Z ≫ c.a U (X ⊗ Y) Z ≫ U ◁ (α_ X Y Z).hom) := by
      rw [← d.avg_comp_right]
      congr 1
      funext U
      simp [Change.fam]
    have h3 : d.zeta ((X ⊗ Y) ⊗ Z) ≫ c.a X Y Z =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          (α_ U X Y).hom ▷ Z ≫ (α_ U (X ⊗ Y) Z).hom ≫ U ◁ c.a X Y Z) := by
      rw [zeta_eq_avg, ← d.avg_comp_right]
      congr 1
      funext U
      simp
    have h4 : (α_ X Y Z).hom ≫ X ◁ d.avg (c.fam Y Z) =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          c.a (U ⊗ X) Y Z ≫ (α_ U X (Y ⊗ Z)).hom) := by
      rw [← d.slide X (c.fam Y Z) (fun g => c.fam_naturality Y Z g), ← d.avg_comp_left]
      congr 1
      funext U
      rw [hp]
      simp [Change.fam]
    have h5 : (α_ X Y Z).hom ≫ d.avg (c.fam X (Y ⊗ Z)) =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          (α_ (U ⊗ X) Y Z).hom ≫ c.a U X (Y ⊗ Z)) := by
      rw [← d.avg_comp_left]
      congr 1
      funext U
      rw [hp]
      simp [Change.fam]
    rw [h1, h2, h3, h4, h5, ← d.avg_add, ← d.avg_add, ← d.avg_add]
    congr 1
    funext U
    rw [← Preadditive.comp_add, ← Preadditive.comp_add, ← Preadditive.comp_add, hc U X Y Z]

end AveragingData

end CatLib.TensorCategory.Ocneanu
