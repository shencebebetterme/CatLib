/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:49:59 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CentralFunctor

/-!
# The regular algebra of a symmetric fiber functor

EGNO 9.9.19 takes the right adjoint at the unit. Commutativity already holds
for a braided functor into an arbitrary braided monoidal category. This form
does not require the caller to supply a separate lift to the Drinfeld center.
-/

@[expose] public section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory BraidedCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} (a : F ⊣ R)

/-- The transpose of the multiplication is the product of the counits,
which is symmetric by naturality of the target braiding. -/
theorem inducedUnit_commutative_of_braided : IsCommMonObj (inducedUnitAlgebra a).X where
  mul_comm := by
    let A := (inducedUnitAlgebra a).X
    let e := a.counit.app (𝟙_ D)
    apply (a.homEquiv _ _).symm.injective
    change F.map ((β_ A A).hom ≫ μ[A]) ≫ e = F.map μ[A] ≫ e
    apply (cancel_epi (Functor.LaxMonoidal.μ F A A)).mp
    rw [F.map_comp, Category.assoc, ← Category.assoc, Functor.LaxBraided.braided,
      Category.assoc]
    erw [inducedUnit_mul_counit a]
    rw [← braiding_naturality_assoc]
    erw [braiding_leftUnitor]
    rw [unitors_equal]
    rfl

end CatLib.TensorFunctor
