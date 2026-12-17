/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:10:56 +08:00
-/
module

public import CatLib.TensorCategory.Classification
public import CatLib.CategoryTheory.Homological.MonadBar
public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.TensorCategory.Module.RegularModuleHom

/-! # The Hochschild cochain complex of an internal algebra (EGNO (7.79))

Cochains of degree n are maps out of the n-fold tensor power into an
arbitrary bimodule. To retain both outer actions, identify these maps with
right-linear maps on the bar construction of the left multiplication monad.
The regular bimodule recovers coefficients in the algebra itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

open MonoidalLeftAction MonObj
open scoped MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)

/-- Tensor powers are associated to the right, with the tensor unit at degree zero. -/
abbrev power := tensorPowerObject A.X

/-- The monad `A ⊗ (−)` on right A-modules. -/
abbrev leftMonad := leftActionMonad (RightModules A.X) A.X

/-- An internal bimodule as an algebra for left multiplication on right modules. -/
abbrev bimodule (M : Bimod A A) := (Bimodule.toActionModules A A).obj M

/-- The regular bimodule used as the source of the relative bar construction. -/
abbrev regular := bimodule A (Bimod.regular A)

/-- The unreduced right-module terms. -/
abbrev barTerm := MonadBar.term (leftMonad A) (regular A).A

/-- Removing the free right factor identifies the bar term in degree n with
the free right module on the tensor power `A^n`. -/
def freeIso : (n : ℕ) → (rightModuleMonad A.X).free.obj (power A n) ≅ barTerm A n
  | 0 => RightModules.freeUnitIsoRegular A.X
  | n+1 => (RightModules.tensorModuleAssoc A.X A.X (power A n) (RightModules.regular A.X)) ≪≫
      (actionLeft (RightModules A.X) A.X).mapIso (freeIso n)

section Linear
variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

instance leftMonad_additive : (leftMonad A).toFunctor.Additive where
  map_add := by
    intro X Y f g
    apply Monad.Algebra.Hom.ext
    change (𝟙 A.X ⊗ₘ (f.f + g.f)) = (𝟙 A.X ⊗ₘ f.f) + (𝟙 A.X ⊗ₘ g.f)
    simp only [id_tensorHom,MonoidalPreadditive.whiskerLeft_add]

instance leftMonad_linear : (leftMonad A).toFunctor.Linear k where
  map_smul := by
    intro X Y f r
    apply Monad.Algebra.Hom.ext
    change (𝟙 A.X ⊗ₘ (r • f.f)) = r • (𝟙 A.X ⊗ₘ f.f)
    simp only [id_tensorHom,MonoidalLinear.whiskerLeft_smul]

variable (M : Bimod A A)

/-- Identifying cochains with maps on the bar terms is the free right-module adjunction. -/
def cochainEquiv (n : ℕ) : (power A n ⟶ M.X) ≃ₗ[k] (barTerm A n ⟶ (bimodule A M).A) :=
  (LinearAdjunction.homEquiv k (rightModuleMonad A.X).adj (power A n) (bimodule A M).A).trans
    (Linear.homCongr k (freeIso A n) (Iso.refl _))

/-- The Hochschild differential on the actual tensor-power Hom spaces. -/
def differential (n : ℕ) : (power A n ⟶ M.X) →ₗ[k] (power A (n+1) ⟶ M.X) :=
  (cochainEquiv A k M (n+1)).symm.toLinearMap ∘ₗ
    MonadBar.linearDifferential (leftMonad A) (regular A) (bimodule A M) k n ∘ₗ
    (cochainEquiv A k M n).toLinearMap

theorem differential_sq (n : ℕ) (f : power A n ⟶ M.X) :
    differential A k M (n+1) (differential A k M n f) = 0 := by
  simp only [differential,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [show MonadBar.linearDifferential _ _ _ k (n+1) (MonadBar.linearDifferential _ _ _ k n _) = 0
    from MonadBar.differential_sq _ _ _ n _, map_zero]

/-- The internal Hochschild cochain complex with bimodule coefficients. -/
def complex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (power A n ⟶ M.X))
    (fun n => ModuleCat.ofHom (differential A k M n)) (fun n => by ext f; exact differential_sq A k M n f)

end Linear
end CatLib.InternalHochschild
