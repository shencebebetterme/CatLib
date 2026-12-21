/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:27:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Triple
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Associativity of tensor-stable cotensors -/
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
variable (M N P : Comodule H)
local notation "L" => S.obj (S.obj M N) P
local notation "R" => S.obj M (S.obj N P)

theorem li_co :
    co L ≫ H ◁ S.li M N P = S.li M N P ≫ outer M (N.A ⊗ P.A) := by
  rw [li,expandLeft,whiskerLeft_comp,S.left_co_assoc,whiskerLeft_comp,
    ← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,S.left_co]
  unfold outer
  monoidal

def assocIso : L ≅ R := Comonad.Coalgebra.isoMk (S.triple M N P) (by
  change co L ≫ H ◁ S.forward M N P = S.forward M N P ≫ co R
  rw [← cancel_mono (H ◁ S.i M (S.obj N P)),assoc,assoc,← whiskerLeft_comp,
    S.forward_i,S.left_co,S.forward_i_assoc,
    ← cancel_mono (H ◁ M.A ◁ S.i N P),assoc,← whiskerLeft_comp,S.forwards_fac,S.li_co,
    assoc,assoc,← associator_naturality_right,← whisker_exchange_assoc,← assoc,S.forwards_fac]
  rfl)

@[reassoc] theorem assoc_i :
    (S.assocIso M N P).hom.f ≫ S.i M (S.obj N P) ≫ M.A ◁ S.i N P =
      S.i (S.obj M N) P ≫ S.i M N ▷ P.A ≫ (α_ M.A N.A P.A).hom := by
  change S.forward M N P ≫ _ = _
  rw [S.forward_i_assoc,S.forwards_fac]
  rfl

@[reassoc] theorem assoc_inv_i :
    (S.assocIso M N P).inv.f ≫ S.i (S.obj M N) P ≫ S.i M N ▷ P.A =
      S.i M (S.obj N P) ≫ M.A ◁ S.i N P ≫ (α_ M.A N.A P.A).inv := by
  change S.backward M N P ≫ _ = _
  rw [S.backward_i_assoc,S.backwards_fac]
  rfl

end Cotensor
end CatLib.Bimonad
