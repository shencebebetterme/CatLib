/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:13:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Morita
public import CatLib.FusionCategory.Witt.CentralFunctor

/-! # The commutative adjoint algebra of a module category -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open MonObj TensorFunctor

/- A central lift reversing the braiding also makes the algebra of the right
adjoint commutative. -/
section
local instance rev (N : Type*) [Category* N] [MonoidalCategory N] : BraidedCategory (Center N) :=
  reverseBraiding (Center N)

theorem commutative_of_reverse {B N : Type*} [Category* B] [Category* N]
    [MonoidalCategory B] [BraidedCategory B] [MonoidalCategory N]
    (T : B ⥤ Center N) [T.Braided]
    {I : N ⥤ B} (j : T ⋙ Center.forget N ⊣ I) :
    IsCommMonObj (inducedUnitAlgebra j).X where
  mul_comm := by
    let A := (inducedUnitAlgebra j).X
    let e := j.counit.app (𝟙_ N)
    let P := T ⋙ Center.forget N
    apply (j.homEquiv _ _).symm.injective
    change P.map ((β_ A A).hom ≫ μ[A]) ≫ e = P.map μ[A] ≫ e
    apply (cancel_epi (Functor.LaxMonoidal.μ P A A)).mp
    have br : Functor.LaxMonoidal.μ P A A ≫ P.map (β_ A A).hom =
        ((T.obj A).2.β (T.obj A).1).inv ≫ Functor.LaxMonoidal.μ P A A := by
      change (𝟙 _ ≫ (Functor.LaxMonoidal.μ T A A).f) ≫ (T.map (β_ A A).hom).f =
        _ ≫ 𝟙 _ ≫ (Functor.LaxMonoidal.μ T A A).f
      rw [id_comp]
      have h := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := T) A A)
      change _ = (Center.braiding (T.obj A) (T.obj A)).inv.f ≫ _ at h
      rw [show (Center.braiding (T.obj A) (T.obj A)).inv.f =
          ((T.obj A).2.β (T.obj A).1).inv from IsIso.Iso.inv_hom _] at h
      exact h
    rw [P.map_comp, assoc, ← assoc, br, assoc]
    erw [inducedUnit_mul_counit j]
    apply (cancel_epi ((T.obj A).2.β (T.obj A).1).hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact FullCenter.product_crossing (FusionCenter.centralMap_unit (T.obj A) e) e

end

open MonoidalOpposite DualModuleCategory
attribute [local instance] endofunctorMonoidalCategory

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]
local notation "D" => DualModuleCategory C M k
local notation "L" => curriedActionMop C M
local notation "J" => centerAction (C := C) (M := M) (k := k)

attribute [local instance] actionLeft_preservesFiniteColimits additiveRight

/-- Theorem 4.9 for the entire module category. -/
def algebra : CommMon (Center C) := by
  let a := liftAdj k C M
  letI := reverseBraiding (Center D)
  letI : (J).Braided := centerActionBraided k C M
  let := commutative_of_reverse J a
  exact CommMon.mk (inducedUnitAlgebra a).X

theorem algebra_obj : (algebra k C M).X = adjoint k C M := rfl

end CatLib.ActionEnd
