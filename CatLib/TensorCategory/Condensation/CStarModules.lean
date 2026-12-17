/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:42:43 +08:00
-/
module

public import CatLib.CategoryTheory.CStarSubcategory
public import CatLib.TensorCategory.Condensation.FiniteModules
public import CatLib.TensorCategory.Condensation.QSystem
public import CatLib.TensorCategory.Condensation.LocalModules

/-! # The C*-category of dagger modules over a Q-system

For dagger modules, the adjoint of an intertwiner is its ambient adjoint.
Their norm is its ambient norm. Since the intertwiner spaces are
finite-dimensional, each endomorphism image is a closed star subalgebra,
so a positive endomorphism `f† f` admits a square root among the intertwiners.
The same formulas hold for local dagger modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [UnitaryMonoidalCategory C]
  {A : C} [MonObj A] (h : IsNormalizedQSystem A)

/-- The faithful dagger functor sends a module map to the intertwiner of carriers. -/
abbrev daggerForget : h.daggerModule.FullSubcategory ⥤ C := h.daggerModule.ι ⋙ (rightModuleMonad A).forget

variable [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]

/-- For a normalized Q-system, the dagger intertwiners form a C*-category with
`‖f‖ = ‖U(f)‖` and `U(f†) = U(f)†`. -/
@[instance_reducible] def moduleCStar : CStarCategory h.daggerModule.FullSubcategory := by
  let F := h.daggerForget
  let (X Y : h.daggerModule.FullSubcategory) : FiniteDimensional ℂ (X ⟶ Y) :=
    FiniteDimensional.of_injective (F.mapLinearMap ℂ) F.map_injective
  exact CStarCategory.ofFaithful F (fun _ => rfl)

variable [BraidedCategory C]

/-- Compatible modules obeying `ρ ∘ c_{A,M} ∘ c_{M,A} = ρ`. -/
def localDaggerModules : ObjectProperty h.daggerModule.FullSubcategory := fun M => IsLocalModule A M.obj

/-- The local dagger modules inherit the same Banach norms and positive cones. -/
@[instance_reducible] def localModuleCStar : CStarCategory (h.localDaggerModules).FullSubcategory := by
  let P := h.localDaggerModules
  letI : DaggerCategory P.FullSubcategory := {
    dagger f := ObjectProperty.homMk (dagger f.hom)
    dagger_id X := ObjectProperty.hom_ext _ (DaggerCategory.dagger_id X.obj)
    dagger_comp f g := ObjectProperty.hom_ext _ (DaggerCategory.dagger_comp f.hom g.hom)
    dagger_dagger f := ObjectProperty.hom_ext _ (DaggerCategory.dagger_dagger f.hom) }
  let F := P.ι ⋙ h.daggerForget
  let (X Y : P.FullSubcategory) : FiniteDimensional ℂ (X ⟶ Y) :=
    FiniteDimensional.of_injective (F.mapLinearMap ℂ) F.map_injective
  exact CStarCategory.ofFaithful F (fun _ => rfl)

end CatLib.IsNormalizedQSystem
