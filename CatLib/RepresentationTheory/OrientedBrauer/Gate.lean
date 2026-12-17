/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:34:11 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireContraction

/-! # Elementary moves on an oriented Brauer row

An elementary move crosses two adjacent strands, creates two adjacent
endpoints, or contracts adjacent partners. Moving past a newly
inserted endpoint either passes the move on to the smaller matching
or pulls the endpoint at the other leg of a contraction to the front.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {k : Type u} (σ : Option k)

/-- An elementary move, allowed at any depth. -/
inductive Gate : List Bool → List Bool → Type
  | stay (l : List Bool) : Gate l l
  | cup (x : Bool) (l : List Bool) : Gate l (x :: dualColor σ x :: l)
  | cap (x y : Bool) (h : y = dualColor σ x) (l : List Bool) : Gate (x :: y :: l) l
  | swap (x y : Bool) (l : List Bool) : Gate (x :: y :: l) (y :: x :: l)
  | under (x : Bool) {l m} (g : Gate l m) : Gate (x :: l) (x :: m)

variable {σ} [CommRing k] (t : k)
local notation "V" => strand t σ
local notation "w" => word t σ

/-- Realization of an elementary move. -/
def Gate.run : ∀ {l m}, Gate σ l m → (w l ⟶ w m)
  | _, _, .stay _ => 𝟙 _
  | _, _, .cup x l => create (strandPair t σ x).coevaluation' (w l)
  | _, _, .cap _ _ h l => contract (OrientedBrauer.cap t σ h) (w l)
  | _, _, .swap x y l => exchange (V x) (V y) (w l)
  | _, _, .under x g => V x ◁ g.run

variable {l m n : List Bool}

theorem Gate.slide (x : Bool) (g : Gate σ m n) (p : Insert (dualColor σ x) l m) :
    (∃ (r : List Bool) (a : Gate σ l r) (q : Insert (dualColor σ x) r n),
      fork t σ x p ≫ V x ◁ g.run t = a.run t ≫ fork t σ x q) ∨
    (∃ (q : Insert x n l) (c : k), fork t σ x p ≫ V x ◁ g.run t = c • q.pull t σ) := by
  induction g generalizing l with
  | stay => exact Or.inl ⟨_,.stay _,p,by simp [run]; exact Category.comp_id _⟩
  | cup y r =>
    exact Or.inl ⟨_, .cup y l, .there y (.there _ p), fork_create t σ x p y⟩
  | swap y z r =>
    cases p with
    | here =>
      refine Or.inl ⟨_, .stay _, .there z (.here _), ?_⟩
      rw [run,run,Category.id_comp,fork_here,fork,Insert.push,Insert.push,
        whiskerLeft_id,Category.comp_id]
    | there _ q =>
      cases q with
      | here =>
        refine Or.inl ⟨_, .stay _, .here _, ?_⟩
        rw [run,run,Category.id_comp,fork_here,fork,Insert.push,Insert.push,
          whiskerLeft_id,Category.comp_id,Category.assoc,←whiskerLeft_comp,
          exchange_cancel]
        erw [whiskerLeft_id,Category.comp_id]
      | there _ q => exact Or.inl ⟨_,.swap y z _,.there z (.there y q),fork_exchange t σ x q y z⟩
  | cap y z h r =>
    cases p with
    | here =>
      have hz := h.trans (dualColor_dualColor σ x)
      cases hz
      exact Or.inr ⟨.here _, σ.getD 1, fork_tail t σ x r⟩
    | there _ q =>
      cases q with
      | here =>
        have eq := dualColor_eq σ h
        rw [dualColor_dualColor] at eq
        subst y
        exact Or.inr ⟨.here _, 1, by rw [one_smul]; exact fork_tail_cross t σ x r⟩
      | there _ q =>
        exact Or.inl ⟨_,.cap y z h _,q,fork_contract t σ x q y z (OrientedBrauer.cap t σ h)⟩
  | under y g ih =>
    cases p with
    | here =>
      refine Or.inl ⟨_, g, .here _, ?_⟩
      rw [run, fork_here, fork_here, create_natural]
    | there _ p =>
      rcases ih p with ⟨r,a,q,h⟩ | ⟨q,c,h⟩
      · refine Or.inl ⟨_,.under y a,.there y q,?_⟩
        rw [run,run,fork_there,fork_there,Category.assoc,← exchange_natural,
          ← whiskerLeft_comp_assoc,h,whiskerLeft_comp,Category.assoc]
      · refine Or.inr ⟨.there y q,c,?_⟩
        rw [run,fork_there,Category.assoc,← exchange_natural,← whiskerLeft_comp_assoc,
          h,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Insert.pull]

end CatLib.OrientedBrauer
