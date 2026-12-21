/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:32:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.LeftHopf
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The cofree functor is strong monoidal -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)
local notation "T" => tensorComonad H

theorem erase_tensor (X Y : C) :
    outer (free H X) (H ⊗ Y) ≫ H ◁ (scalar H X ⊗ₘ scalar H Y) =
      (H ⊗ X) ◁ scalar H Y ≫ (α_ H X Y).hom := by
  change ((Δ[H] ▷ X ≫ (α_ H H X).hom) ▷ (H ⊗ Y) ≫ (α_ H (H ⊗ X) (H ⊗ Y)).hom) ≫ _ = _
  rw [MonoidalCategory.tensorHom_def,whiskerLeft_comp]
  calc
    _ = 𝟙 _ ⊗≫ ((Δ[H] ▷ X ≫ (α_ H H X).hom) ≫ H ◁ scalar H X) ▷ (H ⊗ Y) ⊗≫
        (H ⊗ X) ◁ scalar H Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      have t : (Δ[H] ▷ X ≫ (α_ H H X).hom) ≫ H ◁ scalar H X = 𝟙 _ := (T).right_counit X
      rw [t,id_whiskerRight]
      monoidal

theorem adj_e (X : C) : (T).adj.counit.app X = scalar H X := id_comp _

theorem adj_u (M : Comodule H) : ((T).adj.unit.app M).f = co M := by
  change M.a ≫ (T).map (𝟙 M.A) = M.a
  rw [(T).map_id,comp_id]

theorem cofree_tensor (X Y : C) :
    letI := S.monoidal
    letI := S.forgetOplax
    letI := (T).adj.rightAdjointLaxMonoidal
    (Functor.LaxMonoidal.μ (T).cofree X Y).f =
      S.leftOperator (free H X) Y ≫ (α_ H X Y).hom := by
  change ((T).adj.unit.app (S.obj (free H X) (free H Y))).f ≫
    H ◁ (S.i (free H X) (free H Y) ≫ ((T).adj.counit.app X ⊗ₘ (T).adj.counit.app Y)) = _
  rw [adj_u,adj_e,adj_e]
  rw [whiskerLeft_comp,S.left_co_assoc,leftOperator,assoc]
  exact congrArg (S.i (free H X) (free H Y) ≫ ·) ((assoc _ _ _).symm.trans (erase_tensor (H := H) X Y))

theorem cofree_unit :
    letI := S.monoidal
    letI := S.forgetOplax
    letI := (T).adj.rightAdjointLaxMonoidal
    (Functor.LaxMonoidal.ε (T).cofree).f = (ρ_ H).inv :=
  by
    change ((T).adj.unit.app (unit H)).f ≫ H ◁ ε[H] = _
    rw [adj_u]
    exact ComonObj.comul_counit H

@[instance_reducible] def cofreeMonoidal :
    letI := S.monoidal
    (T).cofree.Monoidal := by
  let := S.monoidal
  let := S.forgetOplax
  let := (T).adj.rightAdjointLaxMonoidal
  have : IsIso (Functor.LaxMonoidal.ε (T).cofree) := by
    refine @Comonad.coalgebra_iso_of_iso _ _ (T) _ _ _ ?_
    rw [S.cofree_unit]
    exact inferInstanceAs (IsIso (ρ_ H).inv)
  have (X Y : C) : IsIso (Functor.LaxMonoidal.μ (T).cofree X Y) := by
    refine @Comonad.coalgebra_iso_of_iso _ _ (T) _ _ _ ?_
    rw [S.cofree_tensor]
    exact inferInstanceAs (IsIso (S.leftOperator (free H X) Y ≫ (α_ H X Y).hom))
  exact Functor.Monoidal.ofLaxMonoidal (T).cofree

theorem adj_monoidal :
    letI := S.monoidal
    letI := S.forgetOplax
    letI := S.cofreeMonoidal
    (T).adj.IsMonoidal :=
  by
    let := S.monoidal
    let := S.forgetOplax
    let := S.cofreeMonoidal
    exact ⟨rfl,fun _ _ => rfl⟩

theorem left_hopf (M : Comodule H) (X : C) :
    letI := S.monoidal
    letI := S.forgetOplax
    IsIso (Adjunction.left (T).adj M X) :=
  by
    change IsIso (S.i M (free H X) ≫ M.A ◁ (T).adj.counit.app X)
    rw [adj_e]
    exact inferInstanceAs (IsIso (S.leftOperator M X))

end Cotensor
end CatLib.Bimonad
