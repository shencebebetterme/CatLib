/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:45:44 +08:00
-/
module

public import CatLib.Models.RankFour.InvolutionSymbols
public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.FusionCategory.FSymbol.Vacuum
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # Generating bases for the two rank-four involution rules

The dual required by the vacuum condition is read from the table. Its
zigzag is nonzero whether or not the generator is self-dual.
-/

@[expose] public section
namespace CatLib.RankFour.FreeInvolution
open CategoryTheory MonoidalCategory FSymbol
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (paired : Bool)
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = (model paired).table)

theorem table_entry : ∀ d i j k, (model d).table i j k =
    if allows d i j k then 1 else 0 := by decide

include h in
theorem unital_basis :
    ∃ (R : Realization ℂ C (allows paired)) (u : 𝟙_ C ≅ R.X 0),
      R.IsUnital 0 u ∧ R.Generates ∧ R.X = (fun i => (e i).rep) ∧ Admissible paired R.fSymbol := by
  have table (i j k : Label) :
      fusionMultiplicity ℂ (e i).rep (e j).rep (e k).rep = if allows paired i j k then 1 else 0 := by
    change categoryTable ℂ e i j k = _
    rw [h]
    exact table_entry paired i j k
  obtain ⟨q,a⟩ := (model paired).table_laws.simple_labels ℂ e h
  obtain ⟨R,u,hu,g,l⟩ := Realization.of_numbering (N := allows paired) e 0 q
    (unit_left paired) (unit_right paired) table
  let : ExactPairing (R.X 2) (R.X (partner paired)) := by
    rw [l]
    exact exactPairingCongrRight (X := (e 2).rep)
      (eqToIso (congrArg SimpleClass.rep (a 2)) ≪≫ fusionDualClassRepIso ℂ (e 2))
  exact ⟨R,u,hu,g,l,R.fSymbol_supported,R.fSymbol_pentagon,R.fSymbol_normalized hu,
    ⟨_,R.fSymbol_isInverse⟩,R.vacuum_ne_zero hu 2 (partner paired)⟩

end CatLib.RankFour.FreeInvolution
