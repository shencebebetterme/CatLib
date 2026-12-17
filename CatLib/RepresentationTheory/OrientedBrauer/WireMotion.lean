/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:32:20 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireSigns

/-! # Moving a new arc past adjacent endpoints -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {k : Type u} [CommRing k] (t : k) (σ : Option k)

local notation "V" => strand t σ
local notation "w" => word t σ

/-- Pull the selected endpoint to the front. -/
def Insert.pull {x : Bool} : ∀ {l m}, Insert x l m →
    (w m ⟶ V x ⊗ w l)
  | _, _, .here _ => 𝟙 _
  | _, _, .there y p => V y ◁ p.pull ≫ exchange (V y) (V x) _

variable (x : Bool) {l m : List Bool} (p : Insert (dualColor σ x) l m)

theorem fork_here (l : List Bool) :
    fork t σ x (.here l) = create (strandPair t σ x).coevaluation' (w l) := by
  rw [fork, Insert.push, whiskerLeft_id, Category.comp_id]

/-- Equivalently one may first create the pair one position further
right and then cross the leading strand to the left. -/
theorem fork_there (y : Bool) :
    fork t σ x (.there y p) =
      V y ◁ fork t σ x p ≫ exchange (V y) (V x) (w m) := by
  rw [fork, Insert.push, fork, whiskerLeft_comp, whiskerLeft_comp, Category.assoc]
  erw [exchange_natural, ← exchange_create (V y) (strandPair t σ x).coevaluation',
    Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc, exchange_cancel,
    whiskerLeft_id, Category.id_comp]

/-- Creating a disjoint pair before the moving partner. -/
theorem fork_create (y : Bool) :
    fork t σ x p ≫ V x ◁ create (strandPair t σ y).coevaluation' (w m) =
      create (strandPair t σ y).coevaluation' (w l) ≫
        fork t σ x (.there y (.there (dualColor σ y) p)) := by
  simp only [fork_there, whiskerLeft_comp, Category.assoc, word]
  rw [create_natural_assoc, ← exchange_create (V x) (strandPair t σ y).coevaluation' (w m)]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, exchange_cancel, whiskerLeft_id, Category.id_comp,
    exchange_cancel, Category.comp_id]

/-- Contracting a disjoint pair before the moving partner. -/
theorem fork_contract (y z : Bool) (e : V y ⊗ V z ⟶ 𝟙_ (Word t σ)) :
    fork t σ x (.there y (.there z p)) ≫ V x ◁ contract e (w m) =
      contract e (w l) ≫ fork t σ x p := by
  simp only [fork_there, whiskerLeft_comp, Category.assoc, word]
  rw [← exchange_contract, exchange_cancel_assoc,
    ← whiskerLeft_comp_assoc (V y) (exchange _ _ _),
    exchange_cancel, whiskerLeft_id, Category.id_comp, contract_natural]

/-- A crossing disjoint from the inserted arc commutes with it. -/
theorem fork_exchange (y z : Bool) :
    fork t σ x (.there y (.there z p)) ≫ V x ◁ exchange (V y) (V z) (w m) =
      exchange (V y) (V z) (w l) ≫ fork t σ x (.there z (.there y p)) := by
  simp only [fork_there, whiskerLeft_comp, Category.assoc, word]
  rw [exchange_braid, ← exchange_natural_assoc]

end CatLib.OrientedBrauer
