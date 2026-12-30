/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:42:22 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.QuotientSection
public import CatLib.TensorCategory.Condensation.BimoduleAlgebra
public import CatLib.TensorCategory.Module.SeparableFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Separability in a tower of associative algebras

For `A → B` with separable base, a separability section into `B ⊗_A B`
lifts to `B ⊗ B`. The projector onto the balanced tensor product commutes
with the two outer multiplications by `B`.

This generalizes the tower argument in `Condensation.EtaleTower` by Ce Shen.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

namespace Bimodule
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : Mon C}
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (M : Bimod A A) [MonObj M]

local notation "U" => Bimod.forget (A := A) (B := A)
local notation "B" => CategoryTheory.Functor.obj (U) M
local notation "u" => CategoryTheory.Functor.map (U) η[M]

open scoped CategoryTheory.Obj

/-- Ambient multiplication is linear in the second argument. -/
def extensionAction : RightModules.tensorModule A.X B (right M) ⟶ right M where
  f := μ[B]
  h := by
    change μ[B] ▷ A.X ≫ M.actRight = ((α_ B B A.X).hom ≫ B ◁ M.actRight) ≫ μ[B]
    erw [← unit_mul_right M, ← whisker_exchange_assoc, MonObj.mul_assoc]
    monoidal

private theorem extension_left_outer (i : right M ⟶ (rightModuleMonad A.X).free.obj B)
    (lin : μ[B] ≫ i.f = B ◁ i.f ≫ (α_ B B A.X).inv ≫ μ[B] ▷ A.X) :
    μ[B] ▷ B ≫ balancedProjector M M i =
      (α_ B B B).hom ≫ B ◁ balancedProjector M M i ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
  let l := M.actLeft
  change μ[B] ▷ B ≫ i.f ▷ B ≫ (α_ B A.X B).hom ≫ B ◁ l =
    (α_ B B B).hom ≫ B ◁ (i.f ▷ B ≫ (α_ B A.X B).hom ≫ B ◁ l) ≫ (α_ B B B).inv ≫ μ[B] ▷ B
  rw [← comp_whiskerRight_assoc, lin]
  calc
    _ = (B ◁ i.f) ▷ B ≫ (α_ B B A.X).inv ▷ B ≫ (α_ (B ⊗ B) A.X B).hom ≫ μ[B] ▷ (A.X ⊗ B) ≫ B ◁ l := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem extension_right_outer (i : right M ⟶ (rightModuleMonad A.X).free.obj B) :
    B ◁ μ[B] ≫ balancedProjector M M i =
      (α_ B B B).inv ≫ balancedProjector M M i ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] := by
  let l := M.actLeft
  have lin : l ▷ B ≫ μ[B] = (α_ A.X B B).hom ≫ A.X ◁ μ[B] ≫ l := by
    dsimp only [l]
    erw [← unit_mul_left M, comp_whiskerRight, Category.assoc, MonObj.mul_assoc]
    erw [whisker_exchange_assoc u μ[B]]
    monoidal
  change B ◁ μ[B] ≫ i.f ▷ B ≫ (α_ B A.X B).hom ≫ B ◁ l =
    (α_ B B B).inv ≫ (i.f ▷ B ≫ (α_ B A.X B).hom ≫ B ◁ l) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]
  erw [whisker_exchange_assoc i.f μ[B]]
  calc
    _ = i.f ▷ (B ⊗ B) ≫ (α_ B A.X (B ⊗ B)).hom ≫ B ◁ ((α_ A.X B B).inv ≫ l ▷ B ≫ μ[B]) := by
      rw [lin, Iso.inv_hom_id_assoc]
      monoidal
    _ = _ := by monoidal

/-- Over any separable base, an algebra in the monoidal category of
bimodules is separable if and only if its underlying algebra is. -/
theorem forget_separable_iff (base : IsSeparableAlgebraObject A.X) :
    IsSeparableAlgebraObject (B) ↔ IsSeparableAlgebraObject M := by
  refine ⟨separable_of_forget M, fun sep => ?_⟩
  obtain ⟨s, hs, split⟩ := base
  let d := rightModuleSeparation s hs split
  let e := d.freeRetract (right M)
  let i := e.i
  have lin : μ[B] ≫ i.f = B ◁ i.f ≫ (α_ B B A.X).inv ≫ μ[B] ▷ A.X := by
    have nat := d.liftMap_naturality _ (extensionAction M)
    change μ[B] ≫ d.liftMap (right M) = d.liftMap (RightModules.tensorModule A.X B (right M)) ≫ μ[B] ▷ A.X at nat
    rw [rightModuleSeparation_tensor] at nat
    exact nat.trans (Category.assoc ..)
  let j := tensorSection M M i
  let : Epi (Functor.LaxMonoidal.μ (U) M M) := coequalizer.π_epi ..
  have proj : Functor.LaxMonoidal.μ (U) M M ≫ j = balancedProjector M M i := quotient_section ..
  refine separable_of_tensorator_section (U) M j rfl ?_ ?_ ?_ sep
  · exact section_quotient M M i (congrArg Monad.Algebra.Hom.f e.retract)
  · erw [proj]
    exact extension_left_outer M i lin
  · erw [proj]
    exact extension_right_outer M i

end Bimodule
end CatLib
