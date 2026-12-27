/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:37:14 +08:00
-/
module

public import CatLib.TwoCategory.Generator

/-! # Resolution of a 1-cell into its matrix components

If `P` is the direct sum of the objects `D j`, a 1-cell `b : G ⟶ P`
is the biproduct of its components `(b ≫ π j) ≫ ι₀ j` in the hom
category. We give explicit projection and inclusion 2-cells by prescribing
their images under postcomposition with each object projection.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
open scoped Classical

variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]
    {ι : Type*} {D : ι → B} {P G : B}

namespace ProductCone
variable (p : ProductCone D P) {f g : G ⟶ P}

/-- Lift a single entry to a 2-cell, with zero in every other coordinate. -/
def cellAt (j : ι) (a : f ≫ p.π j ⟶ g ≫ p.π j) : f ⟶ g :=
  (p.existsUnique_cell (f := f) (g := g)
    (Function.update (fun _ => 0) j a)).exists.choose

@[simp] theorem cellAt_self (j : ι) (a : f ≫ p.π j ⟶ g ≫ p.π j) :
    p.cellAt j a ▷ p.π j = a :=
  ((p.existsUnique_cell (f := f) (g := g)
    (Function.update (fun _ => 0) j a)).exists.choose_spec j).trans
      (Function.update_self _ _ _)

theorem cellAt_ne (j l : ι) (a : f ≫ p.π j ⟶ g ≫ p.π j) (h : l ≠ j) :
    p.cellAt j a ▷ p.π l = 0 :=
  ((p.existsUnique_cell (f := f) (g := g)
    (Function.update (fun _ => 0) j a)).exists.choose_spec l).trans
      (Function.update_of_ne h _ _)

end ProductCone

namespace DirectSum
variable (p : DirectSum D P) (b : G ⟶ P)

/-- Projection of the `j`-component back to its own coordinate. -/
def componentIso (j : ι) :
    ((b ≫ p.π j) ≫ p.ι₀ j) ≫ p.π j ≅ b ≫ p.π j :=
  α_ _ _ _ ≪≫ ((b ≫ p.π j) ◁ᵢ p.diagonal j) ≪≫ ρ_ _

/-- The projection 2-cell from `b` to its `j`-component. -/
def componentProjection (j : ι) : b ⟶ (b ≫ p.π j) ≫ p.ι₀ j :=
  p.toProductCone.cellAt j (p.componentIso b j).inv

/-- The inclusion 2-cell from the `j`-component to `b`. -/
def componentInclusion (j : ι) : (b ≫ p.π j) ≫ p.ι₀ j ⟶ b :=
  p.toProductCone.cellAt j (p.componentIso b j).hom

variable [LocallyAdditive B]

/-- Each projection has the corresponding inclusion as a section.
The off-diagonal identity is zero because the object sum is orthogonal. -/
@[simp] theorem componentInclusion_projection (j : ι) :
    p.componentInclusion b j ≫ p.componentProjection b j = 𝟙 _ := by
  apply p.toProductCone.hom_ext
  intro l
  by_cases h : l = j
  · subst l
    rw [comp_whiskerRight, id_whiskerRight]
    simp only [componentInclusion, componentProjection, ProductCone.cellAt_self, Iso.hom_inv_id]
  · have z : IsZero (((b ≫ p.π j) ≫ p.ι₀ j) ≫ p.π l) :=
      ((precomp (D l) (b ≫ p.π j)).map_isZero (p.offDiagonal j l (Ne.symm h))).of_iso (α_ _ _ _)
    exact z.eq_of_src _ _

theorem componentInclusion_projection_ne {j l : ι} (h : j ≠ l) :
    p.componentInclusion b j ≫ p.componentProjection b l = 0 := by
  apply p.toProductCone.hom_ext
  intro t
  rw [comp_whiskerRight, show (0 : _ ⟶ _) ▷ p.π t = 0 from (postcomp G (p.π t)).map_zero _ _]
  by_cases ht : t = j
  · subst t
    rw [componentProjection, ProductCone.cellAt_ne _ _ _ _ h, comp_zero]
  · rw [componentInclusion, ProductCone.cellAt_ne _ _ _ _ ht, zero_comp]

variable [Fintype ι]

/-- At coordinate `l` only the summand with `j = l` survives. -/
theorem resolution_total :
    (∑ j, p.componentProjection b j ≫ p.componentInclusion b j) = 𝟙 b := by
  apply p.toProductCone.hom_ext
  intro l
  change (postcomp G (p.π l)).map _ = (postcomp G (p.π l)).map (𝟙 b)
  rw [Functor.map_sum, CategoryTheory.Functor.map_id, Finset.sum_eq_single l]
  · change (p.componentProjection b l ≫ p.componentInclusion b l) ▷ p.π l = 𝟙 (b ≫ p.π l)
    rw [comp_whiskerRight]
    simp only [componentProjection, componentInclusion, ProductCone.cellAt_self, Iso.inv_hom_id]
  · intro j _ h
    change (p.componentProjection b j ≫ p.componentInclusion b j) ▷ p.π l = 0
    rw [comp_whiskerRight, componentProjection, ProductCone.cellAt_ne _ _ _ _ (Ne.symm h), zero_comp]
  · simp

/-- Resolution of the identity 2-cell through the summands of the target.
This statement also applies to an empty family. -/
theorem resolution :
    ∃ (i : ∀ j, b ⟶ (b ≫ p.π j) ≫ p.ι₀ j)
      (r : ∀ j, (b ≫ p.π j) ≫ p.ι₀ j ⟶ b), (∑ j, i j ≫ r j) = 𝟙 b :=
  ⟨p.componentProjection b, p.componentInclusion b, p.resolution_total b⟩

/-- The resolution is the bicone of the component 1-cells. -/
def resolutionBicone : Bicone (fun j => (b ≫ p.π j) ≫ p.ι₀ j) where
  pt := b
  π := p.componentProjection b
  ι := p.componentInclusion b
  ι_π j l := by
    by_cases h : j = l
    · subst l
      simp
    · rw [dite_eq_right h, p.componentInclusion_projection_ne b h]

/-- The component 2-cells exhibit `b` as the biproduct in its hom category. -/
def resolutionBilimit : (p.resolutionBicone b).IsBilimit :=
  isBilimitOfTotal _ (p.resolution_total b)

/-- The identity 1-cell is a biproduct of the diagonal matrix entries.
Removing the left unitors gives literal composites of the projections with
their inclusions, as used in the matrix description of direct sums. -/
def identityBicone : Bicone (fun j => p.π j ≫ p.ι₀ j) where
  pt := 𝟙 P
  π j := p.componentProjection (𝟙 P) j ≫ (λ_ (p.π j)).hom ▷ p.ι₀ j
  ι j := (λ_ (p.π j)).inv ▷ p.ι₀ j ≫ p.componentInclusion (𝟙 P) j
  ι_π i j := by
    by_cases h : i = j
    · subst j
      simp [reassoc_of% p.componentInclusion_projection (𝟙 P) i]
    · simp [h, reassoc_of% p.componentInclusion_projection_ne (𝟙 P) h]

theorem identity_total :
    (∑ j, p.identityBicone.π j ≫ p.identityBicone.ι j) = 𝟙 (𝟙 P) := by
  simpa [identityBicone] using! p.resolution_total (𝟙 P)

/-- The identity bicone is a biproduct, including for the empty family. -/
def identityBilimit : p.identityBicone.IsBilimit :=
  isBilimitOfTotal _ p.identity_total

/-- A retraction through `P` is the sum of the composites through its
individual summands. Unlike the resolution of `b` itself, this resolution
of a retract need not be orthogonal. -/
theorem resolution_of_retract {Y : B} {f : P ⟶ Y} {z : G ⟶ Y} (c : Retract z (b ≫ f)) :
    ∃ (i : ∀ j, z ⟶ (b ≫ p.π j) ≫ p.ι₀ j ≫ f)
      (r : ∀ j, (b ≫ p.π j) ≫ p.ι₀ j ≫ f ⟶ z), (∑ j, i j ≫ r j) = 𝟙 z := by
  obtain ⟨u,v,h⟩ := p.resolution b
  let F := postcomp G f
  refine ⟨fun j => c.i ≫ F.map (u j) ≫ (α_ (b ≫ p.π j) (p.ι₀ j) f).hom,
    fun j => (α_ (b ≫ p.π j) (p.ι₀ j) f).inv ≫ F.map (v j) ≫ c.r, ?_⟩
  have total : ∑ j, F.map (u j ≫ v j) = 𝟙 (b ≫ f) := by
    rw [← Functor.map_sum, h, CategoryTheory.Functor.map_id]
    rfl
  calc
    _ = ∑ j, c.i ≫ (F.map (u j ≫ v j) ≫ c.r) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [CategoryTheory.Functor.map_comp]
      dsimp [F, postcomp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      dsimp [F, postcomp] at total ⊢
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
      exact (congrArg (fun t : b ≫ f ⟶ b ≫ f => c.i ≫ t ≫ c.r) total).trans
        (by rw [Category.id_comp, c.retract])

end DirectSum

variable [LocallyAdditive B]

/-- A condensation onto `X` from a sum `P` resolves the identity loop
of `X` through the summands of `P`. -/
theorem Condensation.resolution [Fintype ι] {X : B} (c : Condensation P X)
    (p : DirectSum D P) :
    ∃ (i : ∀ j, 𝟙 X ⟶ (c.g ≫ p.π j) ≫ p.ι₀ j ≫ c.f)
      (r : ∀ j, (c.g ≫ p.π j) ≫ p.ι₀ j ≫ c.f ⟶ 𝟙 X), (∑ j, i j ≫ r j) = 𝟙 (𝟙 X) :=
  p.resolution_of_retract c.g c.retraction

/-- A generator resolves every identity loop through a finite family of
arrows to and from the generator. -/
theorem Generates.resolution (h : Generates G) (X : B) :
    ∃ (n : ℕ) (a : Fin n → (X ⟶ G)) (b : Fin n → (G ⟶ X))
      (i : ∀ j, 𝟙 X ⟶ a j ≫ b j) (r : ∀ j, a j ≫ b j ⟶ 𝟙 X),
      (∑ j, i j ≫ r j) = 𝟙 (𝟙 X) := by
  obtain ⟨n, P, ⟨p⟩, ⟨c⟩⟩ := h X
  exact ⟨n, fun j => c.g ≫ p.π j, fun j => p.ι₀ j ≫ c.f, c.resolution p⟩
end CatLib.TwoCategory
