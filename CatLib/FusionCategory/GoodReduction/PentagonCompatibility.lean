/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:50:15 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonEvaluation

/-! # The scalar compatibility equation implies the fourth cocycle equation -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.DavydovYetter
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M}

/-- Write the face equation using a single binary operation on morphisms.
Keeping the objects and maps as parameters lets the comparison work
without unfolding the iterated tensor spaces. -/
private def sixFaces {C : Type*} [Category* C] [Preadditive C] (t : C → C → C)
    (m : ∀ {X Y Z W : C}, (X ⟶ Y) → (Z ⟶ W) → (t X Z ⟶ t Y W))
    (a : ∀ W X Y, t (t W X) Y ⟶ t W (t X Y))
    (p : ∀ W X Y Z, t (t (t W X) Y) Z ⟶ t W (t X (t Y Z))) : Prop :=
  ∀ W X Y Z : C, ∀ T : C,
    a (t (t W X) Y) Z T ≫ p W X Y (t Z T) +
    m (m (a W X Y) (𝟙 Z)) (𝟙 T) ≫
      p W (t X Y) Z T ≫ m (𝟙 W) (a X Y (t Z T)) +
    m (m (a W X Y) (𝟙 Z)) (𝟙 T) ≫
      m (a W (t X Y) Z) (𝟙 T) ≫
      a W (t (t X Y) Z) T ≫ m (𝟙 W) (p X Y Z T) =
    m (p W X Y Z) (𝟙 T) ≫ a W (t X (t Y Z)) T ≫
      m (𝟙 W) (a X (t Y Z) T) ≫
      m (𝟙 W) (m (𝟙 X) (a Y Z T)) +
    p (t W X) Y Z T ≫ a W X (t Y (t Z T)) +
    m (a (t W X) Y Z) (𝟙 T) ≫
      p W X (t Y Z) T ≫
      m (𝟙 W) (m (𝟙 X) (a Y Z T))

private theorem closed_of_sixFaces {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    (p : PentagonFamily C)
    (h : sixFaces (· ⊗ ·) (fun f g => f ⊗ₘ g) (fun W X Y => (α_ W X Y).hom) p) :
    p.Closed := by
  intro W X Y Z T
  simpa only [id_tensorHom,MonoidalCategory.tensorHom_id] using h W X Y Z T

/-- The scalar defect, after projection to the residue field, is a genuine
four-cocycle on arbitrary direct sums of simples. -/
theorem closed (A : N.Recoupling k)
    {P : Quad I M k} (h : Supported N P) (hc : Closed A.F P) : (family A P).Closed :=
  closed_of_sixFaces _ (show sixFaces (C := GradedVec k I) N.tensor
      (fun f g => N.tensorHom f g) (Rules.assocHom A) (homFour N P) from closed_homFour A h hc)

end CatLib.FusionMultiplicity.PentagonCoordinates
