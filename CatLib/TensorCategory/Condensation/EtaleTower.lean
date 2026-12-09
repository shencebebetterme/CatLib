module

public import CatLib.TensorCategory.Condensation.QuotientSection
public import CatLib.TensorCategory.Condensation.SeparableExtension
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Separability in a tower of commutative algebras

For `A → B` with separable base, a separability section into `B ⊗_A B`
lifts to `B ⊗ B`. The projector onto the balanced tensor product commutes
with the two outer multiplications by `B`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

/-- A separable algebra stays separable under a lax monoidal functor when
the tensorator `q` splits by `j` and `j ∘ q` commutes with the outer actions. -/
theorem separable_of_tensorator_section {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    (X : C) [MonObj X] [MonObj (F.obj X)]
    (j : F.obj (X ⊗ X) ⟶ F.obj X ⊗ F.obj X)
    (mul : Functor.LaxMonoidal.μ F X X ≫ F.map μ[X] = μ[F.obj X])
    (split : j ≫ Functor.LaxMonoidal.μ F X X = 𝟙 _)
    (left : μ[F.obj X] ▷ F.obj X ≫ Functor.LaxMonoidal.μ F X X ≫ j =
      (α_ _ _ _).hom ≫ F.obj X ◁ (Functor.LaxMonoidal.μ F X X ≫ j) ≫ (α_ _ _ _).inv ≫ μ[F.obj X] ▷ F.obj X)
    (right : F.obj X ◁ μ[F.obj X] ≫ Functor.LaxMonoidal.μ F X X ≫ j =
      (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ F X X ≫ j) ▷ F.obj X ≫ (α_ _ _ _).hom ≫ F.obj X ◁ μ[F.obj X])
    (sep : IsSeparableAlgebraObject X) : IsSeparableAlgebraObject (F.obj X) := by
  open Functor.LaxMonoidal in
    let B := F.obj X
    let q := Functor.LaxMonoidal.μ F X X
    let : IsSplitEpi q := IsSplitEpi.mk' ⟨j, split⟩
    let : Epi (B ◁ q) := inferInstanceAs (Epi ((tensorLeft B).map q))
    let : Epi (q ▷ B) := inferInstanceAs (Epi ((tensorRight B).map q))
    have lm : Functor.LaxMonoidal.μ F X (X ⊗ X) ≫ F.map (α_ X X X).inv ≫ F.map (μ[X] ▷ X) ≫ j =
        B ◁ j ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
      apply (cancel_epi (B ◁ q)).mp
      dsimp only [B, q] at *
      rw [Functor.LaxMonoidal.associativity_inv_assoc, ← μ_natural_left_assoc,
        ← comp_whiskerRight_assoc, mul, left, Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc]
    have rm : Functor.LaxMonoidal.μ F (X ⊗ X) X ≫ F.map (α_ X X X).hom ≫ F.map (X ◁ μ[X]) ≫ j =
        j ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] := by
      apply (cancel_epi (q ▷ B)).mp
      dsimp only [B, q] at *
      rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
        ← whiskerLeft_comp_assoc, mul, right, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]
    obtain ⟨s, hs, sec⟩ := sep
    refine ⟨F.map s ≫ j, ⟨?_, ?_⟩, ?_⟩
    · rw [← mul, Category.assoc, ← Functor.map_comp_assoc, hs.1]
      simp only [Functor.map_comp, Category.assoc, ← μ_natural_right_assoc, lm, mul, whiskerLeft_comp]
      rfl
    · rw [← mul, Category.assoc, ← Functor.map_comp_assoc, hs.2]
      simp only [Functor.map_comp, Category.assoc, ← μ_natural_left_assoc, rm, mul, comp_whiskerRight]
      rfl
    · rw [← mul, Category.assoc, ← Category.assoc j, split, Category.id_comp, ← Functor.map_comp, sec, F.map_id]

namespace LocalModules
open RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B]
  (u : A ⟶ B) [IsMonHom u]
local notation "L" => ofExtension u

/-- The multiplication of `B` acts on its restricted module by `B ⊗ B ⟶ B`. -/
def extensionAction : tensorModule A B (L).obj ⟶ (L).obj where
  f := μ[B]
  h := by
    change μ[B] ▷ A ≫ B ◁ u ≫ μ[B] =
      ((α_ B B A).hom ≫ B ◁ (B ◁ u ≫ μ[B])) ≫ μ[B]
    rw [← whisker_exchange_assoc, MonObj.mul_assoc]
    monoidal

private theorem extension_left_outer (i : (L).obj ⟶ (rightModuleMonad A).free.obj B)
    (lin : μ[B] ≫ i.f = B ◁ i.f ≫ (α_ B B A).inv ≫ μ[B] ▷ A) :
    μ[B] ▷ B ≫ balancedProjector (L).obj (L).obj i =
      (α_ B B B).hom ≫ B ◁ balancedProjector (L).obj (L).obj i ≫ (α_ B B B).inv ≫ μ[B] ▷ B := by
  let l := (L).obj.action.braidedLeftAction
  change μ[B] ▷ B ≫ i.f ▷ B ≫ (α_ B A B).hom ≫ B ◁ l =
    (α_ B B B).hom ≫ B ◁ (i.f ▷ B ≫ (α_ B A B).hom ≫ B ◁ l) ≫ (α_ B B B).inv ≫ μ[B] ▷ B
  rw [← comp_whiskerRight_assoc, lin]
  calc
    _ = (B ◁ i.f) ▷ B ≫ (α_ B B A).inv ▷ B ≫ (α_ (B ⊗ B) A B).hom ≫ μ[B] ▷ (A ⊗ B) ≫ B ◁ l := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem extension_right_outer (i : (L).obj ⟶ (rightModuleMonad A).free.obj B) :
    B ◁ μ[B] ≫ balancedProjector (L).obj (L).obj i =
      (α_ B B B).inv ≫ balancedProjector (L).obj (L).obj i ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] := by
  let l := (L).obj.action.braidedLeftAction
  have lin : l ▷ B ≫ μ[B] = (α_ A B B).hom ≫ A ◁ μ[B] ≫ l := by
    dsimp only [l]
    rw [extension_leftAction, comp_whiskerRight, Category.assoc, MonObj.mul_assoc]
    erw [whisker_exchange_assoc u μ[B]]
    monoidal
  change B ◁ μ[B] ≫ i.f ▷ B ≫ (α_ B A B).hom ≫ B ◁ l =
    (α_ B B B).inv ≫ (i.f ▷ B ≫ (α_ B A B).hom ≫ B ◁ l) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]
  erw [whisker_exchange_assoc i.f μ[B]]
  calc
    _ = i.f ▷ (B ⊗ B) ≫ (α_ B A (B ⊗ B)).hom ≫ B ◁ ((α_ A B B).inv ≫ l ▷ B ≫ μ[B]) := by
      rw [lin, Iso.inv_hom_id_assoc]
      monoidal
    _ = _ := by monoidal

variable [IsCommMonObj A] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- For a separable base algebra, `B` is separable precisely when its
relative multiplication `B ⊗_A B ⟶ B` is separable in the local category. -/
theorem fromExtension_separable_iff (base : IsSeparableAlgebraObject A) :
    IsSeparableAlgebraObject (fromExtension u).X ↔ IsSeparableAlgebraObject B := by
  refine ⟨fun sep => ?_, fromExtension_separable u⟩
  obtain ⟨s, hs, split⟩ := base
  let d := rightModuleSeparation s hs split
  let e := d.freeRetract (L).obj
  let i := e.i
  have lin : μ[B] ≫ i.f = B ◁ i.f ≫ (α_ B B A).inv ≫ μ[B] ▷ A := by
    have nat := d.liftMap_naturality _ (extensionAction u)
    change μ[B] ≫ d.liftMap (L).obj = d.liftMap (tensorModule A B (L).obj) ≫ μ[B] ▷ A at nat
    rw [rightModuleSeparation_tensor] at nat
    exact nat.trans (Category.assoc ..)
  let F := forget A
  let := extensionAlgebra u
  let : MonObj (F.obj L) := ‹MonObj B›
  let j := tensorSection (L).obj (L).obj i
  refine separable_of_tensorator_section F L j ?_ ?_ ?_ ?_ sep
  · rw [forget_tensorator]; exact extensionMul_fac u
  · rw [forget_tensorator]
    exact section_quotient _ _ i (congrArg Monad.Algebra.Hom.f e.retract)
  · simp only [F, forget_tensorator, j, quotient_section]
    exact extension_left_outer u i lin
  · simp only [F, forget_tensorator, j, quotient_section]
    exact extension_right_outer u i

end LocalModules
end CatLib
