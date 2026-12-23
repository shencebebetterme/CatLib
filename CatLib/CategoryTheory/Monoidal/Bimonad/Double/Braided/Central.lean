/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:10:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Modules

/-! # Centrality of the trivial module section -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Augmented
open scoped MonObj ComonObj
variable (A : Augmented C)
variable [BraidedCategory C]
open Functor.OplaxMonoidal

def Central : Prop := ∀ (X : C) (M : A.T.Algebra),
  A.T.map (β_ X M.A).hom ≫ (M ⊗ A.a.trivial X).a =
    (A.a.trivial X ⊗ M).a ≫ (β_ X M.A).hom

theorem Central.mirror (h : A.Central) : A.Mirror := by
  intro X
  let L := A.T.free.obj (𝟙_ C)
  let b : A.a.trivial X ⊗ L ⟶ L ⊗ A.a.trivial X := ⟨(β_ X L.A).hom,h X L⟩
  suffices e : A.a.v X ≫ b = A.a.u X from
    (Iso.eq_comp_inv _).mpr (congrArg Monad.Algebra.Hom.f e)
  apply free_ext
  change A.T.η.app X ≫ (A.a.v X).f ≫ (β_ X (A.T.obj (𝟙_ C))).hom = _
  erw [A.a.v_unit_assoc,braiding_naturality_right,braiding_tensorUnit_right,A.a.u_unit]
  simp

end Augmented

namespace RightAlgebra
open Functor.OplaxMonoidal
variable [BraidedCategory C] (A : C) [BimonObj A]
local notation "R" => action A

theorem split_first (X Y : C) :
    δ (R).T.toFunctor X Y ≫ (R).a.e.app X ▷ (R).T.obj Y =
      (α_ X Y A).hom := by
  let B := central A
  let := tensorReversal C
  exact B.data.toLaxCentralCoalgebra.split_right Y X

theorem split_last (X Y : C) :
    δ (R).T.toFunctor Y X ≫ (R).T.obj Y ◁ (R).a.e.app X =
      (α_ Y X A).hom ≫ Y ◁ (β_ X A).hom ≫ (α_ Y A X).inv := by
  let B := central A
  let := tensorReversal C
  exact B.data.toLaxCentralCoalgebra.split_left X Y

theorem action_central : (action A).Central := by
  intro X M
  change (β_ X M.A).hom ▷ A ≫ δ (R).T.toFunctor M.A X ≫
    (M.a ⊗ₘ (R).a.e.app X) = (δ (R).T.toFunctor X M.A ≫ ((R).a.e.app X ⊗ₘ M.a)) ≫ _
  erw [MonoidalCategory.tensorHom_def',MonoidalCategory.tensorHom_def ((R).a.e.app X),
    ← assoc (δ _ _ _),split_last,← assoc (δ _ _ _),split_first,assoc,assoc,assoc,
    braiding_naturality_right,braiding_tensor_right_hom]
  simp only [assoc]
  erw [Iso.hom_inv_id_assoc]
  rfl

end RightAlgebra
end CatLib.Bimonad
