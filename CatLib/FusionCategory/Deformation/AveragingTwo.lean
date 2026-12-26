/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The averaging homotopy in degree two: first-order changes of a tensor structure on the identity
functor of a multifusion category.
-/
public import CatLib.FusionCategory.Deformation.Averaging.Properties
public import CatLib.FusionCategory.Deformation.MonoidalGauge
public import CatLib.FusionCategory.Deformation.Weights

@[expose] public section
open CatLib
/-! # Vanishing of the second cohomology of the identity functor -/

namespace CatLib.TensorCategory.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

namespace AveragingData

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- **Averaging in degree two.**  For a natural family `n` satisfying the 2-cocycle identity the
weighted partial traces `η Y = ∑ i, w i • ptr_{S i} (n (S i) Y)` form a natural family with
`η X ▷ Y + X ◁ η Y = ζ ≫ n X Y + η (X ⊗ Y)`: the four terms are the weighted partial traces of
the four terms of the 2-cocycle identity at `(U, X, Y)`, conjugated by the associator. -/
theorem exists_primitive_two (n : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hn : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ n Y₁ Y₂ = n X₁ X₂ ≫ (f ⊗ₘ g))
    (hc : ∀ X Y Z : C,
      n X Y ▷ Z ≫ (α_ X Y Z).hom + n (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ n Y Z + (α_ X Y Z).hom ≫ n X (Y ⊗ Z)) :
    ∃ η : ∀ X : C, X ⟶ X, (∀ {X Y : C} (f : X ⟶ Y), f ≫ η Y = η X ≫ f) ∧
      ∀ X Y : C, η X ▷ Y + X ◁ η Y = d.zeta (X ⊗ Y) ≫ n X Y + η (X ⊗ Y) := by
  have hnat : ∀ (Y : C) {U U' : C} (g : U ⟶ U'), g ▷ Y ≫ n U' Y = n U Y ≫ g ▷ Y := by
    intro Y U U' g
    have := hn g (𝟙 Y)
    simpa only [tensorHom_id] using this
  have hnat' : ∀ (U : C) {Y Y' : C} (g : Y ⟶ Y'), U ◁ g ≫ n U Y' = n U Y ≫ U ◁ g := by
    intro U Y Y' g
    have := hn (𝟙 U) g
    simpa only [id_tensorHom] using this
  refine ⟨fun Y => d.avg (fun U => n U Y), fun {X Y} f => ?_, fun X Y => ?_⟩
  · rw [← d.avg_comp_left, ← d.avg_comp_right]
    congr 1
    funext U
    exact hnat' U f
  · have h1 : d.avg (fun U => n U X) ▷ Y =
        d.avg (fun U => (α_ U X Y).inv ≫ n U X ▷ Y ≫ (α_ U X Y).hom) :=
      (d.avg_whiskerRight (fun U => n U X) Y).symm
    have h2 : X ◁ d.avg (fun U => n U Y) =
        d.avg (fun U => (α_ U X Y).inv ≫ n (U ⊗ X) Y ≫ (α_ U X Y).hom) :=
      (d.slide X (fun U => n U Y) (fun g => hnat Y g)).symm
    have h3 : d.zeta (X ⊗ Y) ≫ n X Y = d.avg (fun U => U ◁ n X Y) := by
      rw [zeta_eq_avg, ← d.avg_comp_right]
      congr 1
      funext U
      simp
    rw [h1, h2, h3, ← d.avg_add, ← d.avg_add]
    congr 1
    funext U
    rw [← Preadditive.comp_add, hc U X Y, Preadditive.comp_add, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc]

end AveragingData

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- **Vanishing of the second cohomology of the identity functor.**  In a multifusion category
over an algebraically closed field of characteristic zero every natural family
`n X Y : X ⊗ Y ⟶ X ⊗ Y` satisfying the 2-cocycle identity is the coboundary
`η X ▷ Y + X ◁ η Y - η (X ⊗ Y)` of a natural family `η X : X ⟶ X`. -/
theorem exists_natEnd_of_twoCocycle (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    [Linear k C] [MonoidalPreadditive C] [AdmitsMultifusion k C] (n : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hn : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ n Y₁ Y₂ = n X₁ X₂ ≫ (f ⊗ₘ g))
    (hc : ∀ X Y Z : C,
      n X Y ▷ Z ≫ (α_ X Y Z).hom + n (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ n Y Z + (α_ X Y Z).hom ≫ n X (Y ⊗ Z)) :
    ∃ η : ∀ X : C, X ⟶ X, (∀ {X Y : C} (f : X ⟶ Y), f ≫ η Y = η X ≫ f) ∧
      ∀ X Y : C, n X Y = η X ▷ Y + X ◁ η Y - η (X ⊗ Y) := by
  have : MonoidalLinear k C := AdmitsMultitensor.monoidalLinear
  obtain ⟨d, hd⟩ := exists_averagingData k C
  obtain ⟨η, hη, h⟩ := d.exists_primitive_two n hn hc
  have := hd
  have hinv : ∀ {B B' : C} (f : B ⟶ B'), f ≫ inv (d.zeta B') = inv (d.zeta B) ≫ f := by
    intro B B' f
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, d.zeta_naturality]
  refine ⟨fun X => inv (d.zeta X) ≫ η X, fun {X Y} f => ?_, fun X Y => ?_⟩
  · rw [reassoc_of% (hinv f), hη, Category.assoc]
  · have e1 : inv (d.zeta (X ⊗ Y)) = inv (d.zeta X) ▷ Y := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [d.zeta_tensor, ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight]
    have e2 : inv (d.zeta (X ⊗ Y)) = X ◁ inv (d.zeta Y) := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [d.zeta_tensor', ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id]
    have h' := congrArg (fun t => inv (d.zeta (X ⊗ Y)) ≫ t) (h X Y)
    simp only [Preadditive.comp_add, IsIso.inv_hom_id_assoc] at h'
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, ← e1, ← e2, h']
    abel

end CatLib.TensorCategory.Ocneanu
