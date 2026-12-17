/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:07:17 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.InternalPair

/-! # An internal pair commutes with operations on the suffix -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l m n : List Bool}
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "M" => Matching (dualColor σ)

/-- The first equality expresses naturality in the suffix. The second
is its counterpart when a strand starts at the far left and ends there. -/
structure DisjointPair (f : ∀ S : List Bool, w (l ++ S) ⟶ w (m ++ S)) : Prop where
  natural : ∀ {S T} (g : w S ⟶ w T), onSuffix g l ≫ f T = f S ≫ onSuffix g m
  through : ∀ (x : Bool) {S T} (q : Insert (dualColor σ x) T S),
    fork t σ x (q.after l) ≫ V x ◁ f S = f T ≫ fork t σ x (q.after m)

namespace DisjointPair

theorem comp {f : ∀ S, w (l ++ S) ⟶ w (m ++ S)} {g : ∀ S, w (m ++ S) ⟶ w (n ++ S)}
    (hf : DisjointPair f) (hg : DisjointPair g) :
    DisjointPair (fun S => f S ≫ g S) where
  natural p := by rw [← Category.assoc, hf.natural, Category.assoc, hg.natural, Category.assoc]
  through x {_ _} q := by
    erw [whiskerLeft_comp, ← Category.assoc, hf.through, Category.assoc, hg.through, Category.assoc]

theorem under (x : Bool) {f : ∀ S, w (l ++ S) ⟶ w (m ++ S)} (hf : DisjointPair f) :
    DisjointPair (l := x :: l) (m := x :: m) (fun S => V x ◁ f S) where
  natural p := by erw [onSuffix, onSuffix, ← whiskerLeft_comp, hf.natural, whiskerLeft_comp]; rfl
  through y {_ _} q := by
    erw [Insert.after, Insert.after, fork_there, fork_there, Category.assoc,
      ← exchange_natural, ← Category.assoc, ← whiskerLeft_comp, hf.through,
      whiskerLeft_comp, Category.assoc]

theorem swap (t : k) (σ : Option k) (x y : Bool) (l : List Bool) :
    DisjointPair (l := x :: y :: l) (m := y :: x :: l)
      (fun S => exchange (strand t σ x) (strand t σ y) (word t σ (l ++ S))) where
  natural p := exchange_natural _ _ (onSuffix p l)
  through z {_ _} q := fork_exchange t σ z (q.after l) x y

theorem cup (t : k) (σ : Option k) (x : Bool) (l : List Bool) :
    DisjointPair (l := l) (m := x :: dualColor σ x :: l)
      (fun S => create (strandPair t σ x).coevaluation' (word t σ (l ++ S))) where
  natural p := (create_natural _ (onSuffix p l)).symm
  through z {_ _} q := fork_create t σ z (q.after l) x

theorem first (t : k) (x : Bool) (p : Insert (dualColor σ x) l m) :
    DisjointPair (l := l) (m := x :: m) (fun S => fork t σ x (p.append S)) := by
  induction p with
  | here l =>
    simp only [Insert.append, fork_here]
    exact cup t σ x l
  | @there y l m p ih =>
    simp only [Insert.append, fork_there]
    exact (ih.under y).comp (swap t σ y x m)

end DisjointPair

theorem InternalPair.disjoint (g : InternalPair σ l m) :
    DisjointPair (l := l) (m := m) (fun S => g.run t S) := by
  induction g with
  | first x p => exact DisjointPair.first t x p
  | under x _ ih => exact ih.under x

theorem Adjoins.realized (t : k) {S : List Bool} {a : M (l ++ S)} {b : M (m ++ S)}
    (e : Adjoins (dualColor σ) (S := S) (l := l) (m := m) a b) :
    ∃ g : InternalPair σ l m, a.value t σ ≫ g.run t S = b.value t σ := by
  induction e with
  | first S x p a => exact ⟨.first x p,rfl⟩
  | under x q _ ih =>
    obtain ⟨g,e⟩ := ih
    refine ⟨.under x g,?_⟩
    erw [Matching.value, Matching.value, InternalPair.run, Category.assoc,
      (g.disjoint (t := t)).through x q, ← Category.assoc, e]

end CatLib.OrientedBrauer
