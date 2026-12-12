module

public import CatLib.FusionCategory.Indicators.HigherCyclicRotation

/-!
# Changing the cut of a cyclic tensor

For a pivotal category, a cut between arbitrary blocks `X` and `Y` gives an
equivalence `Hom(𝟙, X ⊗ Y) ≃ Hom(𝟙, Y ⊗ X)`. Applying the tensor law to
`X, Y, 𝟙` proves that moving both blocks around the cut fixes the tensor.
At a trivalent vertex every change of cut also uses an associator.

See Turaev and Virelizier, *On two approaches to 3-dimensional TQFTs*,
§2.1, for the permutation maps on the legs of a vertex.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) {X Y Z : C}

/-- A pair of coupons `a ⊗ₘ b` becomes `b ⊗ₘ a` across the cut. -/
theorem rotateForm_natural {X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p X' Y' (f ≫ (a ⊗ₘ b)) = rotateForm p X Y f ≫ (b ⊗ₘ a) := by
  rw [tensorHom_def a b, ← Category.assoc, rotateForm_natural_rest, rotateForm_natural_first,
    Category.assoc, tensorHom_def' b a]

/-- Complementary rotations satisfy `rot(Y,X) ∘ rot(X,Y) = id`.
The two blocks may have different lengths and unrelated labels. -/
@[simp] theorem rotateForm_rotateForm (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p Y X (rotateForm p X Y f) = f := by
  have h := rotateForm_tensor p X Y (𝟙_ C) (f ≫ X ◁ (ρ_ Y).inv)
  have a : (ρ_ Y).inv ▷ X ≫ (α_ Y (𝟙_ C) X).hom = Y ◁ (λ_ X).inv := by monoidal
  have b : (λ_ X).inv ▷ Y ≫ (α_ (𝟙_ C) X Y).hom = (λ_ (X ⊗ Y)).inv := by monoidal
  have c : (f ≫ X ◁ (ρ_ Y).inv) ≫ (α_ X Y (𝟙_ C)).inv = f ≫ (ρ_ (X ⊗ Y)).inv := by
    monoidal
  rw [rotateForm_natural_rest, Category.assoc, a, rotateForm_natural_rest,
    Category.assoc, b, c, rotateForm_to_unit p (Iso.ext (pivotal_unit_component p))] at h
  exact (cancel_mono (λ_ (X ⊗ Y)).inv).mp h

/-- The equivalence `Hom(𝟙, X ⊗ Y) ≃ Hom(𝟙, Y ⊗ X)` induced by pivotal rotation. -/
def rotateFormEquiv (X Y : C) : (𝟙_ C ⟶ X ⊗ Y) ≃ (𝟙_ C ⟶ Y ⊗ X) where
  toFun := rotateForm p X Y
  invFun := rotateForm p Y X
  left_inv := rotateForm_rotateForm p
  right_inv := rotateForm_rotateForm p

@[simp] theorem rotateFormEquiv_apply (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateFormEquiv p X Y f = rotateForm p X Y f := rfl

@[simp] theorem rotateFormEquiv_symm (X Y : C) :
    (rotateFormEquiv p X Y).symm = rotateFormEquiv p Y X := rfl

/-- Rotate a trivalent vertex from `X ⊗ (Y ⊗ Z)` to `Y ⊗ (Z ⊗ X)`.
The associator restores the chosen right bracketing. -/
def rotateFormTriple (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) : 𝟙_ C ⟶ Y ⊗ (Z ⊗ X) :=
  rotateForm p X (Y ⊗ Z) f ≫ (α_ Y Z X).hom

/-- Rotating twice moves the whole block `X ⊗ Y` past `Z`. -/
theorem rotateFormTriple_twice (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    rotateFormTriple p (rotateFormTriple p f) = rotateForm p (X ⊗ Y) Z (f ≫ (α_ X Y Z).inv) :=
  rotateForm_tensor p X Y Z f

/-- Three successive changes of cut `XYZ ↦ YZX ↦ ZXY ↦ XYZ` fix every tensor. -/
@[simp] theorem rotateFormTriple_period (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    rotateFormTriple p (rotateFormTriple p (rotateFormTriple p f)) = f := by
  rw [rotateFormTriple_twice p f, rotateFormTriple, rotateForm_rotateForm, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Substituting coupons `a, b, c` commutes with moving the cut to `b, c, a`. -/
theorem rotateFormTriple_natural {X' Y' Z' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    rotateFormTriple p (f ≫ (a ⊗ₘ (b ⊗ₘ c))) = rotateFormTriple p f ≫ (b ⊗ₘ (c ⊗ₘ a)) := by
  unfold rotateFormTriple
  rw [rotateForm_natural, Category.assoc, associator_naturality, Category.assoc]

/-- The bijection for `XYZ ↦ YZX` with inverse given by moving two legs. -/
def rotateFormTripleEquiv (X Y Z : C) :
    (𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) ≃ (𝟙_ C ⟶ Y ⊗ (Z ⊗ X)) where
  toFun := rotateFormTriple p
  invFun := fun f => rotateFormTriple p (rotateFormTriple p f)
  left_inv := rotateFormTriple_period p
  right_inv := rotateFormTriple_period p

section Linear
variable (k : Type*) [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a linear category, a change of cut is a linear isomorphism
`Hom(𝟙, X ⊗ Y) ≃ₗ[k] Hom(𝟙, Y ⊗ X)` of invariant spaces. -/
def rotateFormLinearEquiv (X Y : C) : (𝟙_ C ⟶ X ⊗ Y) ≃ₗ[k] (𝟙_ C ⟶ Y ⊗ X) where
  __ := rotateFormEquiv p X Y
  map_add' f g := by
    simp [rotateForm, rotateFormWith, monoidalComp, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by
    simp [rotateForm, rotateFormWith, monoidalComp, Linear.smul_comp, Linear.comp_smul]

end Linear
end CatLib
