/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:34:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Cofree
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Switch

/-! # The right Hopf operator for a central cotensor product -/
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
variable (M : Comodule H) (X : C)
local notation "T" => tensorComonad H

theorem recover_right : S.i (free H X) M ≫ scalar H X ▷ M.A ≫ X ◁ co M =
    S.i (free H X) M ≫ S.swap X M.A := by
  have w := S.transported M X (S.i (free H X) M) (S.condition _ _)
  have c : (Δ[H] ▷ M.A ≫ (α_ H H M.A).hom) ≫ scalar H (H ⊗ M.A) = 𝟙 _ :=
    (T).left_counit M.A
  have t : H ◁ co M ≫ scalar H (H ⊗ M.A) = scalar H M.A ≫ co M := by
    rw [scalar,scalar,whisker_exchange_assoc,leftUnitor_naturality,assoc]
  have h := congrArg (· ≫ X ◁ scalar H (H ⊗ M.A)) w
  rw [assoc _ (X ◁ _),assoc _ (X ◁ _),← whiskerLeft_comp,c,whiskerLeft_id,comp_id,
    ← whiskerLeft_comp,t,whiskerLeft_comp,assoc,← assoc (S.swap X M.A),S.swap_counit] at h
  exact h.symm

variable [IsIso (S.r.s X)]

instance (Y : C) : IsIso (S.swap X Y) := by unfold swap; infer_instance

def sectionMap : X ⊗ M.A ⟶ (H ⊗ X) ⊗ M.A := X ◁ co M ≫ inv (S.swap X M.A)

theorem section_balanced :
    S.sectionMap M X ≫ S.r.first (free H X) M = S.sectionMap M X ≫ second (free H X) M := by
  change S.sectionMap M X ≫ S.step (free H X) M.A = S.sectionMap M X ≫ (H ⊗ X) ◁ co M
  rw [← cancel_mono (S.swap X (H ⊗ M.A)),assoc,assoc,S.swap_comul,S.swap_nat,
    sectionMap,assoc,assoc,IsIso.inv_hom_id_assoc,IsIso.inv_hom_id_assoc,
    ← whiskerLeft_comp,← whiskerLeft_comp,coassoc]

def rightOperator : (S.obj (free H X) M).A ⟶ X ⊗ M.A :=
  S.i (free H X) M ≫ scalar H X ▷ M.A

def rightIso : (S.obj (free H X) M).A ≅ X ⊗ M.A where
  hom := S.rightOperator M X
  inv := (S.p (free H X) M).lift (S.sectionMap M X) (S.section_balanced M X)
  hom_inv_id := by
    rw [← cancel_mono (S.p (free H X) M).incl,assoc,Product.fac,id_comp,
      rightOperator,sectionMap,assoc,← assoc (scalar H X ▷ M.A),← assoc,S.recover_right,
      assoc,IsIso.hom_inv_id,comp_id]
  inv_hom_id := by
    rw [rightOperator,← assoc]
    have t : co M ≫ scalar H M.A = 𝟙 _ := M.counit
    change ((S.p (free H X) M).lift _ _ ≫ (S.p (free H X) M).incl) ≫ _ = _
    rw [Product.fac,sectionMap,assoc,← S.swap_counit,IsIso.inv_hom_id_assoc,
      ← whiskerLeft_comp,t,whiskerLeft_id]

theorem right_hopf :
    letI := S.monoidal
    letI := S.forgetOplax
    IsIso (Adjunction.right (T).adj X M) := by
  change IsIso (S.i (free H X) M ≫ (T).adj.counit.app X ▷ M.A)
  rw [adj_e]
  exact inferInstanceAs (IsIso (S.rightIso M X).hom)

end Cotensor
end CatLib.Bimonad
