module

public import CatLib.TQFT.Blocks

/-!
# Propagation of the vacuum and the elementary sphere blocks

The ordered outgoing label convention of Bakalov–Kirillov,
*Lectures on Tensor Categories and Modular Functors*, §§5.4–5.5,
represents an incoming `X` by the outgoing label `Xᘁ`. In particular
a three-point block with labels `X,Y,Zᘁ` is the actual fusion space
`Hom(Z, X ⊗ Y)`. No crossings are involved in these identifications.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.ModularFunctor

variable {C : Type*} [Category* C]

section Word
variable [MonoidalCategory C]

/-- Remove the vacuum at the seam between two lists of labels,
`⟦L ++ 𝟙 :: R⟧ ≅ ⟦L ++ R⟧`, without permuting either list. -/
def vacuumIso (L R : List C) : word (L ++ (𝟙_ C) :: R) ≅ word (L ++ R) :=
  (wordAppendIso L ((𝟙_ C) :: R)).symm ≪≫
    whiskerLeftIso (word L) (λ_ (word R)) ≪≫ wordAppendIso L R

/-- Pull a final label `X` past the terminal unit of the word,
`⟦L ++ [X]⟧ ≅ ⟦L⟧ ⊗ X`. -/
def wordLastIso (L : List C) (X : C) : word (L ++ [X]) ≅ word L ⊗ X :=
  (wordAppendIso L [X]).symm ≪≫ whiskerLeftIso (word L) (ρ_ X)

end Word

variable (k : Type*) [Field k]

section Linear
variable [Preadditive C] [Linear k C] [MonoidalCategory C] (H : C)

/-- Insert or erase a vacuum boundary anywhere after the handles,
`V(g,L ++ 𝟙 :: R) ≃ₗ[k] V(g,L ++ R)`. -/
def propagateVacuum (g : ℕ) (L R : List C) :
    surfaceBlock H g (L ++ (𝟙_ C) :: R) ≃ₗ[k] surfaceBlock H g (L ++ R) :=
  Linear.homCongr k (Iso.refl (𝟙_ C))
    ((wordAppendIso (List.replicate g H) (L ++ (𝟙_ C) :: R)).symm ≪≫
      whiskerLeftIso (word (List.replicate g H)) (vacuumIso L R) ≪≫
      wordAppendIso (List.replicate g H) (L ++ R))

/-- A one-point block is `Hom(𝟙,X)`. -/
def sphereOne (X : C) : surfaceBlock H 0 [X] ≃ₗ[k] (𝟙_ C ⟶ X) :=
  Linear.homCongr k (Iso.refl _) (ρ_ X)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- The annulus with incoming `X` and outgoing `Y` gives `Hom(X,Y)`. -/
def sphereTwo (X Y : C) : surfaceBlock H 0 [Y, (Xᘁ : C)] ≃ₗ[k] (X ⟶ Y) :=
  Linear.homCongr k (Iso.refl (𝟙_ C)) (whiskerLeftIso Y (ρ_ (Xᘁ : C))) ≪≫ₗ
    Semisimple.bendLast k X (Xᘁ : C) Y

/-- The pair of pants with incoming `Z` and outgoing `X,Y` gives
the full space `Hom(Z, X ⊗ Y)`, including all multiplicities. -/
def sphereThree (X Y Z : C) :
    surfaceBlock H 0 [X, Y, (Zᘁ : C)] ≃ₗ[k] (Z ⟶ X ⊗ Y) :=
  Linear.homCongr k (Iso.refl (𝟙_ C))
    (whiskerLeftIso X (whiskerLeftIso Y (ρ_ (Zᘁ : C))) ≪≫ (α_ X Y (Zᘁ : C)).symm) ≪≫ₗ
    Semisimple.bendLast k Z (Zᘁ : C) (X ⊗ Y)

end Linear

section Tensor
variable [TensorCategory k C] (H : C)

/-- The vacuum sphere has a canonical identification `V(0,[]) ≃ₗ[k] k`. -/
def sphereZero : surfaceBlock H 0 [] ≃ₗ[k] k :=
  (End.linearEquiv (X := 𝟙_ C) (R := k)).symm ≪≫ₗ
    (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.toLinearEquiv

/-- The identity vacuum vector corresponds to the scalar `1`. -/
@[simp] theorem sphereZero_id : sphereZero k H (𝟙 (𝟙_ C)) = 1 :=
  map_one (TensorCategory.unitEndEquiv (k := k) (C := C)).symm

/-- The dimension of a three-point block is its fusion multiplicity `N(X,Y;Z)`. -/
theorem sphereThree_finrank (X Y Z : C) :
    Module.finrank k (surfaceBlock H 0 [X, Y, (Zᘁ : C)]) = fusionMultiplicity k X Y Z :=
  (sphereThree k H X Y Z).finrank_eq

end Tensor
end CatLib.ModularFunctor
