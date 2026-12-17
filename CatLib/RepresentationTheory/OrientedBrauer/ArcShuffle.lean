/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:34:52 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireMotion

/-! # Exchanging two open arcs

When the first two endpoints lie on distinct arcs, the crossing
interchanges the order of insertion of their partners.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

@[reassoc] theorem create_cross {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (Z R : C) :
    create c (Z ⊗ R) ≫ X ◁ exchange Y Z R =
      Z ◁ create c R ≫ exchange Z X (Y ⊗ R) := by
  rw [← exchange_create Z c R, Category.assoc, Category.assoc, ← whiskerLeft_comp,
    exchange_cancel, whiskerLeft_id, Category.comp_id]

@[reassoc] theorem nested_cups {X Y Z W : C} (c : 𝟙_ C ⟶ X ⊗ Y)
    (e : 𝟙_ C ⟶ Z ⊗ W) (R : C) :
    create c R ≫ X ◁ create e (Y ⊗ R) ≫ X ◁ Z ◁ exchange W Y R =
      create e R ≫ Z ◁ create c (W ⊗ R) ≫ exchange Z X (Y ⊗ W ⊗ R) := by
  rw [← whiskerLeft_comp, create_cross, whiskerLeft_comp, create_natural_assoc,
    create_cross]

end

universe u
variable {k : Type u} [CommRing k] (t : k) (σ : Option k)

local notation "V" => strand t σ
local notation "w" => word t σ

variable {x y : Bool} {l m n : List Bool}

/-- The insertions of two distinguishable points can be made in either order. -/
theorem Insert.shuffle (p : Insert y l m) (q : Insert x m n) :
    ∃ (r : List Bool) (a : Insert x l r) (b : Insert y r n),
      V x ◁ p.push t σ ≫ q.push t σ = exchange (V x) (V y) (w l) ≫
        V y ◁ a.push t σ ≫ b.push t σ := by
  induction q generalizing l with
  | here =>
    refine ⟨_, .here _, .there x p, ?_⟩
    rw [push,push,push,whiskerLeft_id,Category.id_comp,exchange_cancel_assoc,Category.comp_id]
  | there z q ih =>
    cases p with
    | here =>
      refine ⟨_,q,.here _,?_⟩
      simp only [push,whiskerLeft_id,Category.id_comp,Category.comp_id]
    | there _ p =>
      obtain ⟨r,a,b,e⟩ := ih p
      refine ⟨_,.there z a,.there z b,?_⟩
      simp only [push, word, whiskerLeft_comp, Category.assoc]
      rw [exchange_natural_assoc, ← whiskerLeft_comp (V z) (V x ◁ p.push t σ), e,
        whiskerLeft_comp, whiskerLeft_comp, exchange_braid_assoc,
        exchange_natural_assoc]

theorem fork_shuffle (x y : Bool) (p : Insert (dualColor σ x) l m)
    (q : Insert (dualColor σ y) m n) :
    ∃ (r : List Bool) (a : Insert (dualColor σ y) l r) (b : Insert (dualColor σ x) r n),
      fork t σ x p ≫ V x ◁ fork t σ y q =
        fork t σ y a ≫ fork t σ x (.there y b) := by
  obtain ⟨r,a,b,e⟩ := p.shuffle t σ q
  refine ⟨_,a,b,?_⟩
  rw [fork_there]
  simp only [fork, word, whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc (V x) (p.push t σ), ← create_natural, whiskerLeft_comp,
    Category.assoc, ← whiskerLeft_comp (V x) (V y ◁ V (dualColor σ y) ◁ p.push t σ),
    ← whiskerLeft_comp (V y), e]
  simp only [whiskerLeft_comp]
  rw [nested_cups_assoc]
  rw [← whiskerLeft_comp_assoc (V y) (a.push t σ), ← create_natural, whiskerLeft_comp,
    Category.assoc, exchange_natural, exchange_natural_assoc]

end CatLib.OrientedBrauer
