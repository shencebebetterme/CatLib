/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:33:30 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireMotion

/-! # Contractions at the new endpoints of an arc -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k : Type u} [CommRing k] (t : k) (σ : Option k)

local notation "V" => strand t σ
local notation "w" => word t σ

variable (x : Bool) {l m : List Bool}

theorem fork_circle (l : List Bool) :
    fork t σ x (.here l) ≫ contract (cap t σ (x := x) rfl) (w l) = t • 𝟙 _ := by
  rw [fork_here, create_contract]
  change (λ_ (w l)).inv ≫ ((pair t σ (x := x) rfl).coevaluation' ≫ _) ▷ w l ≫ _ = _
  rw [cup_cap, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

theorem fork_transpose (l : List Bool) :
    fork t σ x (.here l) ≫ exchange (V x) (V (dualColor σ x)) (w l) =
      σ.getD 1 • create (pair t σ (dualColor_eq σ (x := x) rfl)).coevaluation' (w l) := by
  rw [fork_here, cup_exchange]
  change create ((pair t σ (x := x) rfl).coevaluation' ≫ _) (w l) = _
  rw [cup_reverse t σ rfl (dualColor_eq σ (x := x) rfl)]
  unfold create
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- If the cap hits the first endpoint, the partner slides into
its prescribed place and the surviving row has two fewer endpoints. -/
theorem fork_head (p : Insert (dualColor σ x) l m) :
    fork t σ x (.there (dualColor σ x) p) ≫ contract (cap t σ (x := x) rfl) (w m) =
      p.push t σ := by
  let := strandPair t σ x
  rw [fork_there, Category.assoc, exchange_cap, cap, SymmetricCategory.symmetry_assoc]
  change V (dualColor σ x) ◁ (create (η_ (V x) (V (dualColor σ x))) (w l) ≫
    V x ◁ p.push t σ) ≫ contract (ε_ (V x) (V (dualColor σ x))) (w m) = _
  rw [whiskerLeft_comp, Category.assoc, contract_natural, snake_second_assoc]

/-- If the cap hits the second endpoint immediately after the cup,
straightening produces the symmetry sign. -/
theorem fork_tail (l : List Bool) :
    fork t σ x (.here (x :: l)) ≫
      V x ◁ contract (cap t σ (dualColor_eq σ (x := x) rfl)) (w l) =
        σ.getD 1 • 𝟙 _ := by
  let := strandPair t σ x
  rw [fork_here, cap_reverse t σ _ rfl]
  have eq {X Y Z : Word t σ} (a : k) (e : X ⊗ Y ⟶ 𝟙_ _) :
      contract (a • e) Z = a • contract e Z := by
    unfold contract
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rw [eq, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  exact congrArg (σ.getD 1 • ·) (snake_first (X := V x) (Y := V (dualColor σ x)) (w l))

theorem fork_tail_cross (l : List Bool) :
    fork t σ x (.there x (.here l)) ≫ V x ◁ contract (cap t σ (x := x) rfl) (w l) =
      𝟙 _ := by
  let := strandPair t σ x
  rw [fork, Insert.push, Insert.push, whiskerLeft_id, Category.comp_id,
    Category.assoc, ← whiskerLeft_comp, exchange_cap, cap, SymmetricCategory.symmetry_assoc]
  exact snake_first (X := V x) (Y := V (dualColor σ x)) (w l)

end CatLib.OrientedBrauer
