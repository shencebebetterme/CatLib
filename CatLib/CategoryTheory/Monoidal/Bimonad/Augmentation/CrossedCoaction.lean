/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:44:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.RecoverAntipode
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Oplax
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The right coaction on H ⊗ X from a lax central coalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

def coact (X : C) : H ⊗ X ⟶ (H ⊗ X) ⊗ H :=
  Δ[H] ▷ X ≫ (α_ H H X).hom ≫ H ◁ r.s X ≫ (α_ H X H).inv

theorem coact_counit (X : C) : r.coact X ≫ (H ⊗ X) ◁ ε[H] = (ρ_ (H ⊗ X)).inv := by
  unfold coact
  rw [assoc,assoc,assoc,← associator_inv_naturality_right,← whiskerLeft_comp_assoc,
    r.counit,whiskerLeft_comp,assoc,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,ComonObj.comul_counit]
  monoidal

theorem coact_assoc (X : C) :
    r.coact X ≫ r.coact X ▷ H ≫ (α_ (H ⊗ X) H H).hom = r.coact X ≫ (H ⊗ X) ◁ Δ[H] := by
  have t : Δ[H] ≫ Δ[H] ▷ H = Δ[H] ≫ H ◁ Δ[H] ≫ (α_ H H H).inv := by
    rw [← assoc,ComonObj.comul_assoc,assoc,assoc,Iso.hom_inv_id,comp_id]
  unfold coact
  conv_rhs =>
    rw [assoc,assoc,assoc,← associator_inv_naturality_right,← whiskerLeft_comp_assoc,
      r.comul,whiskerLeft_comp,assoc,← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc]
  rw [assoc,assoc,assoc,comp_whiskerRight,assoc,← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc,← associator_naturality_left_assoc,← comp_whiskerRight_assoc,t]
  monoidal

def coaction (X : C) : Galois.Coaction H (H ⊗ X) :=
  ⟨r.coact X,r.coact_counit X,r.coact_assoc X⟩

theorem split_coact (X Y : C) :
    r.split X Y = (α_ H X Y).inv ≫ r.coact X ▷ Y ≫ (α_ (H ⊗ X) H Y).hom := by
  unfold split CentralHopf.cross coact
  monoidal

end LaxCentralCoalgebra
end CatLib.Bimonad
