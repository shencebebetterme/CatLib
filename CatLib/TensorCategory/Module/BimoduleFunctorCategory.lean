/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:20:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.EilenbergWatts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! # Bimodules as module functors

The object `P` acts by `M ↦ M ⊗_A P`. A bimodule map `b : P → Q`
induces `1_M ⊗_A b` on the balanced quotients.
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

/-- The diagram `(UM ⊗ A) ⊗ P ⇉ UM ⊗ P` computing the carrier of the relative tensor. -/
def balancingDiagram (P : Bimod A B) : RightModules A.X ⥤ WalkingParallelPair ⥤ C where
  obj M := parallelPair (firstMap P M) (secondMap P M)
  map {M N} f := parallelPairHom _ _ _ _ (f.f ▷ A.X ▷ P.X) (f.f ▷ P.X)
    (by change M.a ▷ P.X ≫ f.f ▷ P.X = (f.f ▷ A.X) ▷ P.X ≫ N.a ▷ P.X
        rw [← comp_whiskerRight, ← comp_whiskerRight, RightModules.hom_comm A.X f])
    (by change ((α_ _ _ _).hom ≫ M.A ◁ P.actLeft) ≫ f.f ▷ P.X =
          (f.f ▷ _) ▷ _ ≫ (α_ _ _ _).hom ≫ N.A ◁ P.actLeft
        rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc])
  map_id M := by
    apply NatTrans.ext
    funext j
    cases j <;> change _ = 𝟙 _ <;> simp [parallelPairHom, parallelPairHomMk]
    rfl
  map_comp {M N O} f g := by
    apply NatTrans.ext
    funext j
    cases j <;> simp [parallelPairHom, parallelPairHomMk, comp_whiskerRight]

/-- Tensoring by a bimodule preserves all colimits of a shape `J` preserved by the
three right translations `− ⊗ A`, `− ⊗ B` and `− ⊗ P`. -/
instance preservesColimitsOfShape (P : Bimod A B) (J : Type*) [Category* J] [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (tensorRight A.X)] [PreservesColimitsOfShape J (tensorRight B.X)]
    [PreservesColimitsOfShape J (tensorRight P.X)] : PreservesColimitsOfShape J (tensorByBimodule P) := by
  let U := (rightModuleMonad A.X).forget
  let V := (rightModuleMonad B.X).forget
  let : PreservesColimitsOfShape J ((rightModuleMonad A.X) : C ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape J (tensorRight A.X))
  let : PreservesColimitsOfShape J ((rightModuleMonad B.X) : C ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape J (tensorRight B.X))
  let : PreservesColimitsOfShape J (balancingDiagram P) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    cases j
    · exact inferInstanceAs (PreservesColimitsOfShape J (U ⋙ tensorRight A.X ⋙ tensorRight P.X))
    · exact inferInstanceAs (PreservesColimitsOfShape J (U ⋙ tensorRight P.X))
  let : PreservesColimitsOfShape J (tensorByBimodule P ⋙ V) :=
    inferInstanceAs (PreservesColimitsOfShape J (balancingDiagram P ⋙ colim))
  exact preservesColimitsOfShape_of_reflects_of_preserves (tensorByBimodule P) V

variable {P Q : Bimod A B} (b : P ⟶ Q)

/-- At `M`, a bimodule map `b` acts by `1_M ⊗_A b`. -/
def mapApp (M : RightModules A.X) : (tensorByBimodule P).obj M ⟶ (tensorByBimodule Q).obj M :=
  (RightModules.ofUnitBimod B).map (Bimod.whiskerLeft ((RightModules.toUnitBimod A).obj M) b)

@[reassoc] theorem π_mapApp (M : RightModules A.X) :
    π P M ≫ (mapApp b M).f = M.A ◁ b.hom ≫ π Q M := by
  change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
  rw [ι_colimMap]
  rfl

/-- The maps `1_M ⊗_A b` form an equivariant natural transformation. -/
def mapBimodule : moduleFunctor P ⟶ moduleFunctor Q where
  hom := {
    app := mapApp b
    naturality {M N} f := by
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi (π P M)).mp
      change _ ≫ ((tensorByBimodule P).map f).f ≫ (mapApp b N).f =
        _ ≫ (mapApp b M).f ≫ ((tensorByBimodule Q).map f).f
      rw [π_map_assoc, π_mapApp, π_mapApp_assoc, π_map, whisker_exchange_assoc] }
  comm X M := by
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (X ◁ π P M)).mp
    change _ ≫ (underlyingLineator P M X).hom ≫ (mapApp b _).f =
      _ ≫ (𝟙 X ⊗ₘ (mapApp b M).f) ≫ (underlyingLineator Q M X).hom
    rw [π_lineator_assoc, π_mapApp, id_tensorHom, ← whiskerLeft_comp_assoc, π_mapApp,
      whiskerLeft_comp, Category.assoc, π_lineator]
    change (α_ _ _ _).inv ≫ (X ⊗ M.A) ◁ b.hom ≫ _ = _
    monoidal

/-- The functor `P ↦ (− ⊗_A P)` from bimodules to module functors. -/
def representation (A B : Mon C) : Bimod A B ⥤ ModuleFunctor C (RightModules A.X) (RightModules B.X) where
  obj := moduleFunctor
  map := mapBimodule
  map_id P := by
    apply ModuleFunctor.Hom.ext
    ext M
    apply (cancel_epi (π P M)).mp
    change _ ≫ (mapApp (𝟙 P) M).f = _ ≫ 𝟙 _
    rw [π_mapApp]
    change _ ◁ 𝟙 P.X ≫ _ = _
    simp
  map_comp {P Q R} b c := by
    apply ModuleFunctor.Hom.ext
    ext M
    apply (cancel_epi (π P M)).mp
    change _ ≫ (mapApp (b ≫ c) M).f = _ ≫ (mapApp b M).f ≫ (mapApp c M).f
    rw [π_mapApp, π_mapApp_assoc, π_mapApp]
    change _ ◁ (b.hom ≫ c.hom) ≫ _ = _
    rw [whiskerLeft_comp, Category.assoc]

end tensorByBimodule
end CatLib
