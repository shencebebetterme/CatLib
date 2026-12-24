/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:56:40 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.CompositeResolution
public import CatLib.CategoryTheory.Homological.Bar.MonadResolution
public import CatLib.TensorCategory.Module.Hochschild

/-! # The bar comparison for Hochschild cohomology of algebra objects

The one-sided free resolution of the regular bimodule is a resolution
also relative to the forgetful functor from bimodules to the base.
Only monoidal preadditivity is needed for this assertion.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)
  [Preadditive C] [MonoidalPreadditive C]
local notation "a₀" => Monad.adj (leftMonad A)
local notation "b₀" => Monad.adj (rightModuleMonad A.X)
local notation "T₀" => leftMonad A
local notation "B" => Adjunction.comp (b₀) (a₀)
local notation "U" => Monad.forget (leftMonad A)
local notation "L" => Monad.free (leftMonad A)

/-- The underlying right module of each iterate is free. -/
def barRightFree (n : ℕ) :
    (rightModuleMonad A.X).free.obj (power A n) ≅
      (U).obj (Bar.term ((U) ⋙ (L)) n (regular A)) :=
  freeIso A n ≪≫ Bar.reducedTerm (a₀) (regular A) n

omit [Preadditive C] [MonoidalPreadditive C] in
theorem rightProjective (n : ℕ) :
    IsProjectiveRelativeTo (rightModuleMonad A.X).forget
      ((U).obj (Bar.term ((U) ⋙ (L)) n (regular A))) :=
  (Bar.projective_free (b₀) (power A n)).of_iso (barRightFree A n)

/-- The left bar resolution computes for the composite adjunction. -/
theorem barResolves :
    (Bar.augmented (a₀).counit (regular A)).ComonadResolves (B).toComonad :=
  Bar.compositeResolves (a₀) (b₀) (regular A) (rightProjective A)

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] (M : Bimod A A)

/-- Remove the last free factor to obtain actual tensor-power cochains. -/
def monadIso :
    complex A k M ≅ MonadBar.complex (T₀) (regular A) (bimodule A M) k :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (cochainEquiv A k M i).toModuleIso) (by
    intro i j h
    change i+1 = j at h
    subst j
    simp only [complex, MonadBar.complex, CochainComplex.of_d]
    ext f : 2
    exact ((cochainEquiv A k M (i+1)).apply_symm_apply _).symm)

def barIso :
    complex A k M ≅ Bar.complex (a₀).counit (regular A) k (bimodule A M) :=
  monadIso A k M ≪≫ (Bar.algebraIso (T₀) k (regular A) (bimodule A M)).symm

/-- General algebra-object version of GHS Example 2.11. -/
def comonadEquiv (n : ℕ) :
    (complex A k M).homology n ≃ₗ[k]
      (Bar.complex (B).counit (regular A) k (bimodule A M)).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (barIso A k M)).toLinearEquiv.trans
    (Bar.compositeEquiv (a₀) (b₀) k (regular A) (bimodule A M) n (rightProjective A))

end CatLib.InternalHochschild
