import CatLib.TensorCategory.Pivotal.CyclicWords

/-! # A trivalent vertex in a pivotal category, with three independent colors -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) {X Y Z : C}

example (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p Y X (rotateForm p X Y f) = f := rotateForm_rotateForm p f

example (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    rotateForm p Z (X ⊗ Y) (rotateForm p Y (Z ⊗ X)
      (rotateForm p X (Y ⊗ Z) f ≫ (α_ Y Z X).hom) ≫ (α_ Z X Y).hom) ≫ (α_ X Y Z).hom = f :=
  rotateFormTriple_period p f

example (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    (rotateFormTripleEquiv p Z X Y)
      ((rotateFormTripleEquiv p Y Z X) ((rotateFormTripleEquiv p X Y Z) f)) = f :=
  rotateFormTriple_period p f

example {X' Y' Z' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    rotateFormTriple p (f ≫ (a ⊗ₘ (b ⊗ₘ c))) = rotateFormTriple p f ≫ (b ⊗ₘ (c ⊗ₘ a)) :=
  rotateFormTriple_natural p a b c f

example (k : Type*) [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (f : 𝟙_ C ⟶ X ⊗ Y) :
    (rotateFormLinearEquiv p k Y X).symm f = rotateForm p X Y f := rfl

#print axioms rotateForm_natural
#print axioms rotateForm_rotateForm
#print axioms rotateFormEquiv
#print axioms rotateFormTriple_twice
#print axioms rotateFormTriple_period
#print axioms rotateFormTriple_natural
#print axioms rotateFormTripleEquiv
#print axioms rotateFormLinearEquiv
