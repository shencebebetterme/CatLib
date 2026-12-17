/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:29:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaBimodules
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Relative tensor product as a module functor

A bimodule acts on right modules by relative tensor product. The lineator
is induced by the associator on the unbalanced tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A B : Mon C} (P : Bimod A B)
attribute [local instance] Bimod.monBicategory

/-- Tensor a right module with an internal bimodule over its left algebra. -/
def tensorByBimodule : RightModules A.X ⥤ RightModules B.X :=
  RightModules.toUnitBimod A ⋙ Bicategory.postcomp (Mon.trivial C) P ⋙ RightModules.ofUnitBimod B

namespace tensorByBimodule
variable (M : RightModules A.X)

/-- The two arrows balanced by a relative tensor product. -/
abbrev firstMap := M.a ▷ P.X
abbrev secondMap := (α_ M.A A.X P.X).hom ≫ M.A ◁ P.actLeft

/-- The quotient from the underlying tensor product. -/
def π : M.A ⊗ P.X ⟶ ((tensorByBimodule P).obj M).A :=
  coequalizer.π (firstMap P M) (secondMap P M)

instance epi_π : Epi (π P M) := coequalizer.π_epi ..
instance epi_tensorLeft_π (X : C) : Epi (X ◁ π P M) :=
  inferInstanceAs (Epi ((tensorLeft X).map (coequalizer.π (firstMap P M) (secondMap P M))))
instance epi_tensorRight_π (X : C) : Epi (π P M ▷ X) :=
  inferInstanceAs (Epi ((tensorRight X).map (coequalizer.π (firstMap P M) (secondMap P M))))

@[reassoc] theorem π_action : π P M ▷ B.X ≫ ((tensorByBimodule P).obj M).a =
    (α_ M.A P.X B.X).hom ≫ M.A ◁ P.actRight ≫ π P M :=
  Bimod.TensorBimod.π_tensor_id_actRight ((RightModules.toUnitBimod A).obj M) P

@[reassoc] theorem π_map {M N : RightModules A.X} (f : M ⟶ N) :
    π P M ≫ ((tensorByBimodule P).map f).f = f.f ▷ P.X ≫ π P N := by
  change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
  rw [ι_colimMap]
  rfl

def assocDiagram (X : C) :
    parallelPair (X ◁ firstMap P M) (X ◁ secondMap P M) ≅
      parallelPair (firstMap P (X ⊙ₗ M)) (secondMap P (X ⊙ₗ M)) :=
  parallelPairIso _ _ _ _
    ((α_ X (M.A ⊗ A.X) P.X).symm ≪≫ whiskerRightIso (α_ X M.A A.X).symm P.X)
    (α_ X M.A P.X).symm (by
      change X ◁ (M.a ▷ P.X) ≫ (α_ X M.A P.X).inv =
        ((α_ X (M.A ⊗ A.X) P.X).inv ≫ (α_ X M.A A.X).inv ▷ P.X) ≫
          ((α_ X M.A A.X).hom ≫ X ◁ M.a) ▷ P.X
      monoidal) (by
      change X ◁ ((α_ _ _ _).hom ≫ M.A ◁ P.actLeft) ≫ (α_ _ _ _).inv =
        ((α_ X (M.A ⊗ A.X) P.X).inv ≫ (α_ X M.A A.X).inv ▷ P.X) ≫
        (α_ (X ⊗ M.A) _ _).hom ≫ (X ⊗ M.A) ◁ P.actLeft
      monoidal)

/-- Associativity of ordinary and relative tensor products on underlying objects. -/
def underlyingLineator (X : C) :
    X ⊗ ((tensorByBimodule P).obj M).A ≅ ((tensorByBimodule P).obj (X ⊙ₗ M)).A :=
  (PreservesCoequalizer.iso (tensorLeft X) (firstMap P M) (secondMap P M)).symm ≪≫
    HasColimit.isoOfNatIso (assocDiagram P M X)

@[reassoc] theorem π_lineator (X : C) :
    X ◁ π P M ≫ (underlyingLineator P M X).hom = (α_ X M.A P.X).inv ≫ π P (X ⊙ₗ M) := by
  change (tensorLeft X).map (coequalizer.π _ _) ≫
    (PreservesCoequalizer.iso _ _ _).inv ≫ _ = _
  rw [map_π_preserves_coequalizer_inv_assoc]
  exact HasColimit.ι_isoOfNatIso_hom (assocDiagram P M X) WalkingParallelPair.one

/-- The associativity isomorphism commutes with the remaining right action. -/
def lineator (X : C) : X ⊙ₗ (tensorByBimodule P).obj M ≅ (tensorByBimodule P).obj (X ⊙ₗ M) :=
  Monad.Algebra.isoMk (underlyingLineator P M X) (by
    let : Epi ((X ◁ π P M) ▷ B.X) := (tensorRight B.X).map_epi (X ◁ π P M)
    apply (cancel_epi ((X ◁ π P M) ▷ B.X)).1
    change _ ≫ (underlyingLineator P M X).hom ▷ B.X ≫ _ =
      (X ◁ π P M) ▷ B.X ≫ ((α_ _ _ _).hom ≫ X ◁ ((tensorByBimodule P).obj M).a) ≫ _
    rw [← comp_whiskerRight_assoc, π_lineator, comp_whiskerRight, Category.assoc, π_action]
    simp only [Category.assoc, associator_naturality_middle_assoc]
    rw [← whiskerLeft_comp_assoc, π_action, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
      Category.assoc, π_lineator]
    change _ = _ ≫ _ ≫ _ ≫ _ ≫ π P (X ⊙ₗ M)
    monoidal)

/-- Tensor product with a bimodule commutes coherently with the ambient
left action on module categories. -/
def moduleFunctor : ModuleFunctor C (RightModules A.X) (RightModules B.X) := by
  let F := tensorByBimodule P
  letI : F.LaxLeftLinear C := {
    μₗ := fun X M => (lineator P M X).hom
    μₗ_naturality_left := by
      intro X Y f M
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi (X ◁ π P M)).1
      change _ ≫ (f ⊗ₘ 𝟙 _) ≫ (underlyingLineator P M Y).hom =
        _ ≫ (underlyingLineator P M X).hom ≫ (F.map _).f
      rw [tensorHom_id, whisker_exchange_assoc, π_lineator, π_lineator_assoc, π_map]
      change _ = _ ≫ (f ⊗ₘ 𝟙 M.A) ▷ P.X ≫ _
      rw [tensorHom_id]
      monoidal
    μₗ_naturality_right := by
      intro X M N f
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi (X ◁ π P M)).1
      change _ ≫ (𝟙 X ⊗ₘ (F.map f).f) ≫ (underlyingLineator P N X).hom =
        _ ≫ (underlyingLineator P M X).hom ≫ (F.map _).f
      rw [id_tensorHom, ← whiskerLeft_comp_assoc, π_map, whiskerLeft_comp, Category.assoc,
        π_lineator, π_lineator_assoc, π_map]
      change _ = _ ≫ (𝟙 X ⊗ₘ f.f) ▷ P.X ≫ _
      rw [id_tensorHom]
      monoidal
    μₗ_associativity := by
      intro X Y M
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi ((X ⊗ Y) ◁ π P M)).1
      change _ ≫ (underlyingLineator P M (X ⊗ Y)).hom ≫ (F.map _).f =
        _ ≫ (α_ X Y _).hom ≫ (𝟙 X ⊗ₘ (underlyingLineator P M Y).hom) ≫
          (underlyingLineator P (Y ⊙ₗ M) X).hom
      rw [π_lineator_assoc, π_map, id_tensorHom, associator_naturality_right_assoc,
        ← whiskerLeft_comp_assoc, π_lineator, whiskerLeft_comp, Category.assoc, π_lineator]
      change _ ≫ (α_ X Y M.A).hom ▷ P.X ≫ _ = _
      monoidal
    μₗ_unitality := by
      intro M
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi ((𝟙_ C) ◁ π P M)).1
      change _ ≫ (λ_ _).hom = _ ≫ (underlyingLineator P M _).hom ≫ (F.map _).f
      rw [π_lineator_assoc, π_map]
      change _ = _ ≫ (λ_ M.A).hom ▷ P.X ≫ _
      simp }
  letI (X : C) (M : RightModules A.X) : IsIso (Functor.LaxLeftLinear.μₗ F X M) :=
    (lineator P M X).isIso_hom
  exact { toFunctor := F, linear := ModuleInternalHom.leftLinearOfIsIso F }

end tensorByBimodule

/-- Inverse bimodules act by inverse equivalences of module categories. -/
def moduleEquivalenceOfBimodules (Q : Bimod B A) (u : P.tensorBimod Q ≅ Bimod.regular A)
    (v : Q.tensorBimod P ≅ Bimod.regular B) :
    ModuleEquivalence C (RightModules A.X) (RightModules B.X) where
  toModuleFunctor := tensorByBimodule.moduleFunctor P
  isEquivalence := (rightModulesEquivalenceOfBimodules P Q u v).isEquivalence_functor

end CatLib
