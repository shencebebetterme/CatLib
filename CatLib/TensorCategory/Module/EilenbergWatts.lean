/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:18:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraMorita
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.TensorCategory.Module.RegularModuleFunctors

/-! # The internal Eilenberg–Watts comparison

A module functor `F : C_A → C_B` preserving coequalizers is represented by
the bimodule `F(A_A)`. The comparison `M ⊗_A F(A_A) ≅ F(M)` is equivariant
in `M`. See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §7.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
variable {A B : Mon C}

namespace tensorByBimodule
variable (P : Bimod A B)

/-- The projection `UM ⊙ P_B → M ⊗_A P` is right `B`-linear. -/
abbrev quotient (M : RightModules A.X) :
    M.A ⊙ₗ Bimodule.right P ⟶ (tensorByBimodule P).obj M :=
  Bimodule.quotient ((RightModules.toUnitBimod A).obj M) P

instance (M : RightModules A.X) : Epi (quotient P M) :=
  (rightModuleMonad B.X).forget.epi_of_epi_map (inferInstanceAs (Epi (π P M)))

@[reassoc] theorem quotient_map {M N : RightModules A.X} (f : M ⟶ N) :
    quotient P M ≫ (tensorByBimodule P).map f = f.f ⊵ₗ Bimodule.right P ≫ quotient P N := by
  apply Monad.Algebra.Hom.ext
  change π P M ≫ _ = (f.f ⊗ₘ 𝟙 P.X) ≫ π P N
  rw [tensorHom_id, π_map]

@[reassoc] theorem quotient_lineator (X : C) (M : RightModules A.X) :
    X ⊴ₗ quotient P M ≫ μₗ (moduleFunctor P).toFunctor X M =
      (αₗ X M.A (Bimodule.right P)).inv ≫ quotient P (X ⊙ₗ M) := by
  apply Monad.Algebra.Hom.ext
  change (𝟙 X ⊗ₘ π P M) ≫ (underlyingLineator P M X).hom = _
  rw [id_tensorHom, π_lineator]
  rfl
end tensorByBimodule

namespace ModuleFunctor
variable (F : ModuleFunctor C (RightModules A.X) (RightModules B.X))

/-- The representing `(A,B)`-bimodule is `F(A_A)` with left action `F(μ_A) ∘ μₗ`. -/
abbrev representingBimodule := Bimodule.image F.toFunctor (Bimod.regular A)

variable [PreservesColimitsOfShape WalkingParallelPair F.toFunctor]
open tensorByBimodule

/-- The objectwise comparison sends the relative tensor `M ⊗_A F(A)` to `F(M)`. -/
def eilenbergWattsApp (M : RightModules A.X) :
    (tensorByBimodule F.representingBimodule).obj M ≅ F.toFunctor.obj M :=
  let L := (RightModules.toUnitBimod A).obj M
  Bimodule.tensorImageRightIso F.toFunctor L (Bimod.regular A) ≪≫
    F.toFunctor.mapIso (Bimodule.rightIso (Bimod.rightUnitorBimod L))

@[reassoc] theorem quotient_eilenbergWattsApp (M : RightModules A.X) :
    quotient F.representingBimodule M ≫ (F.eilenbergWattsApp M).hom =
      μₗ F.toFunctor M.A (RightModules.regular A.X) ≫ F.toFunctor.map (RightModules.actionMap M) := by
  let L := (RightModules.toUnitBimod A).obj M
  change Bimodule.quotient L _ ≫ (Bimodule.tensorImageRightIso F.toFunctor L _).hom ≫
    F.toFunctor.map _ = _
  rw [Bimodule.quotient_tensorImage_assoc, ← F.toFunctor.map_comp]
  congr 1
  apply congrArg F.toFunctor.map
  apply Monad.Algebra.Hom.ext
  exact coequalizer.π_desc ..

/-- Eilenberg–Watts in internal modules. The isomorphism
`(− ⊗_A F(A_A)) ≅ F` commutes with the ambient `C`-action. -/
def eilenbergWatts : moduleFunctor F.representingBimodule ≅ F := by
  let P := F.representingBimodule
  let e : (moduleFunctor P).toFunctor ≅ F.toFunctor :=
    NatIso.ofComponents (F.eilenbergWattsApp) (by
      intro M N f
      apply (cancel_epi (quotient P M)).mp
      change _ ≫ (tensorByBimodule P).map f ≫ _ = _ ≫ _ ≫ F.toFunctor.map f
      rw [quotient_map_assoc, quotient_eilenbergWattsApp]
      erw [μₗ_naturality_left_assoc F.toFunctor f.f (RightModules.regular A.X),
        ← F.toFunctor.map_comp, RightModules.actionMap_natural, F.toFunctor.map_comp,
        quotient_eilenbergWattsApp_assoc])
  have h : IsModuleNatTrans C e.hom := by
    intro X M
    apply (cancel_epi (X ⊴ₗ quotient P M)).mp
    change _ ≫ μₗ (moduleFunctor P).toFunctor X M ≫ (F.eilenbergWattsApp _).hom =
      _ ≫ X ⊴ₗ (F.eilenbergWattsApp M).hom ≫ μₗ F.toFunctor X M
    rw [quotient_lineator_assoc, quotient_eilenbergWattsApp, ← actionHomRight_comp_assoc,
      quotient_eilenbergWattsApp, actionHomRight_comp, Category.assoc, μₗ_naturality_right,
      RightModules.actionMap_tensor, F.toFunctor.map_comp, ← Category.assoc (μₗ _ _ _)]
    erw [μₗ_associativity F.toFunctor X M.A (RightModules.regular A.X), Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]
  exact isoMk e h (h.inv e)

end ModuleFunctor
end CatLib
