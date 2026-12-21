/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:59:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.CofreeComparison
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.FreeExactness

/-! # Round trips in the three-way correspondence of Theorem 6.14 -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Exactness
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
open Induced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C}
variable (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal] (p : B a)
local notation "H" => F.obj (𝟙_ C)
attribute [local instance] coalgebra
open LaxCentralCoalgebra
local notation "J" => Equivalence.functor (K a)
variable [∀ X, IsIso (u a X)] [(Comonad.comparison a).IsEquivalence]

local notation "S" => chosen a p
open Functor.LaxMonoidal Functor.Monoidal
local notation "T" => tensorComonad H

theorem cofree_monoidal :
    letI := (S).monoidal
    letI := monoidal a p
    letI := (S).cofreeMonoidal
    (cofreeIso a).hom.IsMonoidal := by
  let := (S).monoidal
  let := monoidal a p
  let := (S).forgetOplax
  let := (S).cofreeMonoidal
  have := (S).adj_monoidal
  constructor
  · apply ((T).adj.homEquiv _ _).symm.injective
    change (((ε (J)).f ≫ F.map (ε U)) ≫ ((cofreeIso a).hom.app (𝟙_ D)).f) ≫
      (T).adj.counit.app _ = (T).forget.map (ε (T).cofree) ≫ (T).adj.counit.app _
    rw [assoc,compare_counit,(T).adj.map_ε_comp_counit_app_unit,
      assoc,a.map_ε_comp_counit_app_unit,undo_unit]
    exact id_comp (η F)
  · intro X Y
    apply ((T).adj.homEquiv _ _).symm.injective
    let i := (cofreeIso a).hom
    change (((μ (J) (U.obj X) (U.obj Y)).f ≫ F.map (μ U X Y)) ≫
        (i.app (X ⊗ Y)).f) ≫ (T).adj.counit.app _ =
      ((T).forget.map (i.app X ⊗ₘ i.app Y) ≫ (T).forget.map (μ (T).cofree X Y)) ≫
        (T).adj.counit.app _
    rw [assoc,assoc,assoc,(T).adj.map_μ_comp_counit_app_tensor,← δ_natural_assoc]
    unfold i
    rw [compare_counit,a.map_μ_comp_counit_app_tensor,← assoc,undo,
      tensorHom_comp_tensorHom]
    erw [compare_counit,compare_counit]
    rfl

omit [U.Monoidal] [a.IsMonoidal] [∀ X, IsIso (u a X)]
  [(Comonad.comparison a).IsEquivalence] in
theorem free_round_trip (R : Monad C) [IsBimonad R] :
    ∃ i : R.adj.toMonad ≅ R,
      i.hom.app (𝟙_ C) ≫ η R.toFunctor = η R.adj.toMonad.toFunctor ∧
      ∀ X Y, i.hom.app (X ⊗ Y) ≫ δ R.toFunctor X Y =
        δ R.adj.toMonad.toFunctor X Y ≫ (i.hom.app X ⊗ₘ i.hom.app Y) := by
  refine ⟨CategoryTheory.Adjunction.adjToMonadIso R,?_,?_⟩
  · exact (id_comp _).trans (comp_id _).symm
  · intro X Y
    change 𝟙 _ ≫ δ R.toFunctor X Y = (δ R.toFunctor X Y ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_comp,comp_id,id_tensorHom_id,comp_id]

end CatLib.Bimonad.Exactness
