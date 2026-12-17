/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:18:13 +08:00
-/
import CatLib.FusionCategory.Rigidity.Ocneanu

/-! # Relative resolutions and Ocneanu rigidity

The resolution and its splitting after forgetting are tested without
`CharZero k`. The final examples test vanishing for a linear tensor
functor, its coefficient groups, and the identity of a fusion category.
-/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.DavydovYetter
noncomputable section
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
  (P Q : RelativeCenter F)

example : (P ⟶ coinducedUnit k F) ≃ (P.1 ⟶ 𝟙_ D) := coinducedUnitEquiv k F P

example : Cobar.Splitting (point k F) (RelativeCenter.forget F) := forgetSplitting k F

example (n : ℕ) : IsInjectiveRelativeTo (RelativeCenter.forget F)
    (Cobar.term (step k F) (𝟙_ (RelativeCenter F)) (n+1)) :=
  injective_term k F _ n

example [HasRightDual Q] (n : ℕ) : IsInjectiveRelativeTo (RelativeCenter.forget F)
    (Cobar.term (step k F) Q (n+1)) := injective_term k F Q n

example (n : ℕ) :
    Cobar.d Q (point k F) n ≫ Cobar.d Q (point k F) (n+1) = 0 := Cobar.d_comp_d _ _ _

variable [CharZero k]

example (n : ℕ) (f : P ⟶ Cobar.term (step k F) Q (n+2))
    (closed : f ≫ Cobar.d Q (point k F) (n+2) = 0) :
    ∃ g : P ⟶ Cobar.term (step k F) Q (n+1), g ≫ Cobar.d Q (point k F) (n+1) = f :=
  exists_primitive k F P Q n f closed

example : IsZero (withCoefficients k F P Q 1) := ocneanu_withCoefficients k F P Q (by decide)
example : IsZero (cohomology k F 2) := ocneanu k F (by decide)
example : IsZero (cohomology k (𝟭 C) 3) := ocneanuRigidity k C (by decide)

#print axioms Cobar.d_comp_d
#print axioms Cobar.Splitting.contract
#print axioms Cobar.Splitting.isZero_cohomology
#print axioms coinducedUnitEquiv
#print axioms forgetSplitting
#print axioms injective_term
#print axioms FusionCategory.centralInductionUnit_split
#print axioms vanishing_of_split
#print axioms exists_primitive
#print axioms ocneanu_withCoefficients
#print axioms ocneanu
#print axioms ocneanuRigidity
