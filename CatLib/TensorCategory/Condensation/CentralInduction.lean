/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:45:39 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.CentralDescent
public import CatLib.TensorCategory.Condensation.FreeLocal

/-! # Free induction into the center after condensation

With the positive tensor product on `C_A`, the reverse lift `X⁻` centralizes
`A⁺`. Free induction in `Z(C)` gives a local module on `X⁻ ⊗ A⁺`, whose
descent gives the central lift of `X ⊗ A`. See DMNO, §§3.3 and 3.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits RightModules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A]

instance : IsCommMonObj (centralAlgebra A).X where
  mul_comm := by
    apply Center.ext
    change (β_ A A).hom ≫ (𝟙 _ ≫ μ[A]) = 𝟙 _ ≫ μ[A]
    simp

/-- The free `A⁺`-module on `X⁻ = (X,c_{-,X}⁻¹)` in the center is local. -/
def freeLocalLift : C ⥤ LocalModules (centralAlgebra A).X :=
  (IsLocalModule (centralAlgebra A).X).lift
    (@Center.ofBraided C _ _ (reverseBraiding C) ⋙ (rightModuleMonad (centralAlgebra A).X).free)
    (fun X => (isLocalModule_free_iff _ _).2 (by
      apply Center.ext
      change (β_ A X).inv ≫ (β_ A X).hom = 𝟙 _
      exact Iso.inv_hom_id _))

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Free induction into `Z(C_A)` with `X ↦ X⁻ ⊗ A⁺` and underlying carrier `X ⊗ A`. -/
def induction : C ⥤ Center (RightModules A) := freeLocalLift A ⋙ toCenter A

/-- Forgetting the induced half-braiding recovers the free-module functor `X ↦ X ⊗ A`. -/
def inductionForgetIso :
    induction A ⋙ Center.forget (RightModules A) ≅ (rightModuleMonad A).free :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl (X ⊗ A)) (by
    change 𝟙 (X ⊗ A) ▷ A ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) =
      ((α_ X A A).hom ≫ X ◁ (𝟙 _ ≫ μ[A])) ≫ 𝟙 (X ⊗ A)
    simp)) (by intro X Y f; apply Monad.Algebra.Hom.ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

end CatLib.CentralCondensation
