/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Signs

/-! # Symmetry and the unit pairing of signed fusion coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

instance positive_simple (i : SimpleClass C) : Simple (positive sd i) :=
  @Functor.simple_of_simple_obj _ _ _ _ _ _ (SphericalCover.forget (SphericalCover.fourthSquare (comparison sd)))
    _ _ _ _ _ (inferInstanceAs (Simple i.rep))

section Multiplicity
variable {D : Type*} [Category* D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D]

theorem fusionMultiplicity_swap_last (A B D' : D) [Simple D'] (e : A ≅ Aᘁ) :
    fusionMultiplicity ℂ A B D' = fusionMultiplicity ℂ A D' B :=
  ((Linear.homCongr ℂ (Iso.refl D') (whiskerRightIso e B)).finrank_eq.trans
    (simple_hom_finrank_swap ℂ D' ((Aᘁ : D) ⊗ B))).trans (tensorLeftHomLinearEquiv ℂ B A (Aᘁ) D').finrank_eq

theorem fusionMultiplicity_swap_outer (A B D' : D) [Simple D'] (e : B ≅ Bᘁ) :
    fusionMultiplicity ℂ A B D' = fusionMultiplicity ℂ D' B A :=
  ((simple_hom_finrank_swap ℂ D' (A ⊗ B)).trans (tensorRightHomLinearEquiv ℂ A B (Bᘁ) D').finrank_eq).trans
    (Linear.homCongr ℂ (Iso.refl A) (whiskerLeftIso D' e.symm)).finrank_eq

/-- Frobenius reciprocity rotates the three legs of a fusion coefficient.
When all three simples are self-dual, the first two factors can be exchanged. -/
theorem fusionMultiplicity_comm_of_selfDual (A B X : D) [Simple A] [Simple B] [Simple X]
    (a : A ≅ Aᘁ) (b : B ≅ Bᘁ) (x : X ≅ Xᘁ) :
    fusionMultiplicity ℂ A B X = fusionMultiplicity ℂ B A X :=
  (fusionMultiplicity_swap_last A B X a).trans
    ((fusionMultiplicity_swap_outer A X B x).trans (fusionMultiplicity_swap_last B X A b))

end Multiplicity

/-- On the spherical cover of a category with self-dual simples the multiplication
of simple classes is commutative, in any rank. -/
theorem coverFusionMultiplicity_comm (i j l : SimpleClass (Cover sd)) :
    fusionMultiplicity ℂ i.rep j.rep l.rep = fusionMultiplicity ℂ j.rep i.rep l.rep :=
  fusionMultiplicity_comm_of_selfDual _ _ _ (cover_selfDual sd i.rep).some
    (cover_selfDual sd j.rep).some (cover_selfDual sd l.rep).some

theorem signedCoefficient_eq_twice_positive (i j l : SimpleClass C) :
    signedCoefficient sd i j l = 2 * (fusionMultiplicity ℂ (positive sd i) (positive sd j) (positive sd l) : ℤ)
      - fusionMultiplicity ℂ i.rep j.rep l.rep := by
  rw [(fusionMultiplicity_signs sd i j l).1, ← signMultiplicity_add sd i j l, signedCoefficient, Nat.cast_add]
  ring

theorem signedCoefficient_swap_last (i j l : SimpleClass C) :
    signedCoefficient sd i j l = signedCoefficient sd i l j := by
  rw [signedCoefficient_eq_twice_positive, signedCoefficient_eq_twice_positive,
    fusionMultiplicity_swap_last _ _ _ (sd i).some,
    fusionMultiplicity_swap_last _ _ _ (cover_selfDual sd (positive sd i)).some]

theorem signedCoefficient_swap_outer (i j l : SimpleClass C) :
    signedCoefficient sd i j l = signedCoefficient sd l j i := by
  rw [signedCoefficient_eq_twice_positive, signedCoefficient_eq_twice_positive,
    fusionMultiplicity_swap_outer _ _ _ (sd j).some,
    fusionMultiplicity_swap_outer _ _ _ (cover_selfDual sd (positive sd j)).some]

/-- Identifying the chosen unit representative with the actual unit preserves its lift. -/
def positiveUnitIso : positive sd (fusionUnitClass ℂ) ≅ 𝟙_ (Cover sd) :=
  SphericalCover.isoMk (fusionUnitClassRepIso ℂ) ((comparison sd).hom.naturality _)

private theorem diagonalOne (i : SimpleClass C) :
    fusionMultiplicity ℂ (positive sd i) (positive sd i) (positive sd (fusionUnitClass ℂ)) = 1 := by
  let X := positive sd i
  let U := positive sd (fusionUnitClass ℂ)
  rw [fusionMultiplicity_swap_last _ _ _ (cover_selfDual sd X).some]
  let e : X ⊗ U ≅ X := whiskerLeftIso X (positiveUnitIso sd) ≪≫ ρ_ X
  exact (Linear.homCongr ℂ (Iso.refl X) e).finrank_eq.trans (finrank_endomorphism_simple_eq_one ℂ X)

/-- The coefficient-of-unit pairing on the signed basis is the identity matrix. -/
theorem signedCoefficient_unit [Fintype (SimpleClass C)] (i j : SimpleClass C) :
    signedCoefficient sd i j (fusionUnitClass ℂ) = if i = j then 1 else 0 := by
  classical
  have fixed : j = fusionDualClass ℂ j := by
    let := simple_rightDual ℂ j.rep
    exact j.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr (sd j))
  have base := fusionMultiplicity_unit ℂ i j
  rw [← fixed] at base
  by_cases eq : i = j
  · subst i
    rw [signedCoefficient_eq_twice_positive, diagonalOne, base]
    simp
  · have bound := (signedCoefficient_bounds sd i j (fusionUnitClass ℂ)).1
    simp only [eq, ite_false] at base ⊢
    rw [base] at bound
    exact abs_nonpos_iff.mp bound

end CatLib.SelfDualSphericalization
