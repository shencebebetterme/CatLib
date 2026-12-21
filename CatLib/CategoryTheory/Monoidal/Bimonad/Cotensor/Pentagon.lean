/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:29:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Naturality
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Coherence for cotensor products -/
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

theorem pentagon (W X Y Z : Comodule H) :
    S.map (S.assocIso W X Y).hom (𝟙 Z) ≫ (S.assocIso W (S.obj X Y) Z).hom ≫
      S.map (𝟙 W) (S.assocIso X Y Z).hom =
    (S.assocIso (S.obj W X) Y Z).hom ≫ (S.assocIso W X (S.obj Y Z)).hom := by
  apply S.ext
  rw [← cancel_mono (W.A ◁ S.i X (S.obj Y Z)),← cancel_mono (W.A ◁ X.A ◁ S.i Y Z)]
  simp only [Comonad.Coalgebra.comp_f,assoc]
  rw [S.wl_assoc,← whiskerLeft_comp_assoc,← whiskerLeft_comp,assoc,S.assoc_i,
    whiskerLeft_comp,S.assoc_i_assoc,S.wr_assoc,whiskerLeft_comp,
    ← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,
    assoc,S.assoc_i,S.assoc_i_assoc,← associator_naturality_right,← whisker_exchange_assoc,
    S.assoc_i_assoc]
  monoidal

end Cotensor
end CatLib.Bimonad
