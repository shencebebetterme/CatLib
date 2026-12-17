/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:19:53 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.InternalPair

/-! # Pulling a gate past an open pair

A gate after an inserted pair either leaves a pair after a gate
on the shorter row, or closes the pair leaving a scalar times a
shuffle. The argument applies before passage to the completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type} [Field k] {t : k} {σ : Option k} {l m n : List Bool}
local notation "w" => word t σ
local notation "V" => strand t σ

/-- Add a pair at arbitrary positions, with no permutation of the old row. -/
inductive AddsArc : ∀ {l m}, (w l ⟶ w m) → Prop
  | first (x : Bool) {l m} (p : Insert (dualColor σ x) l m) :
      AddsArc (l := l) (m := x :: m) (fork t σ x p)
  | under (x : Bool) {l m} {f : w l ⟶ w m} (a : AddsArc f) :
      AddsArc (l := x :: l) (m := x :: m) (V x ◁ f)

theorem AddsArc.length {f : w l ⟶ w m} (a : AddsArc f) : m.length = l.length + 2 := by
  induction a with
  | first x p => simp [p.length]
  | under x _ ih => simp [ih]

theorem Gate.grows (t : k) (g : Gate σ l m) (e : l.length < m.length) :
    AddsArc (g.run t) := by
  induction g with
  | cup x l =>
    erw [Gate.run,← fork_here t σ x l]
    exact .first x (.here l)
  | under x g ih => exact (ih (Nat.lt_of_succ_lt_succ e)).under x
  | cap => simp only [List.length_cons] at e; omega
  | _ => simp at e

theorem arc_transpose (x y : Bool) (h : y = dualColor σ x) (l : List Bool) :
    AddsArc (l := l) (m := x :: y :: l) (create (pair t σ h).coevaluation' (w l)) := by
  subst y
  change AddsArc (l := l) (m := x :: dualColor σ x :: l)
    (create (strandPair t σ x).coevaluation' (w l))
  rw [← fork_here]
  exact .first x (.here _)

theorem arc_close (x y : Bool) (h : y = dualColor σ x) (p : Insert (dualColor σ y) l m) :
    ∃ (f : w (x :: l) ⟶ w m), Shuffle f ∧
      V x ◁ fork t σ y p ≫ contract (cap t σ h) (w m) = σ.getD 1 • f := by
  have e := dualColor_eq σ h
  subst x
  refine ⟨p.push t σ,p.push_shuffle t σ,?_⟩
  have q {X Y : Word t σ} (c : k) (u : X ⊗ Y ⟶ 𝟙_ _) :
      contract (c • u) (w m) = c • contract u (w m) := by
    rw [contract,contract,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]
  rw [fork_left, Category.assoc, exchange_cap, cap_reverse t σ h rfl,
    Linear.comp_smul, q, Linear.comp_smul]
  exact congrArg (σ.getD 1 • ·) (fork_head t σ y p)

theorem AddsArc.slide {f : w l ⟶ w m} (a : AddsArc f) (g : Gate σ m n) :
    (∃ (r : List Bool) (b : Gate σ l r) (u : w r ⟶ w n) (c : k),
      AddsArc u ∧ f ≫ g.run t = c • (b.run t ≫ u)) ∨
    (∃ (v : w l ⟶ w n) (c : k), Shuffle v ∧ f ≫ g.run t = c • v) := by
  induction a generalizing n with
  | @first x l m p =>
    cases g with
    | stay => exact .inl ⟨_,.stay _,_,1,.first x p,by simp [Gate.run]⟩
    | cup y r =>
      refine .inl ⟨_,.cup y l,_,1,((AddsArc.first x p).under _).under _,?_⟩
      erw [Gate.run,Gate.run,one_smul,create_natural]
    | swap y z r =>
      cases p with
      | here =>
        exact .inl ⟨_,.stay _,_,σ.getD 1,
          arc_transpose _ _ (dualColor_eq σ (x := x) rfl) _,
          by rw [Gate.run, Category.id_comp]; exact fork_transpose t σ x _⟩
      | there _ p =>
        refine .inl ⟨_,.stay _,_,1,(AddsArc.first x p).under z,?_⟩
        erw [Gate.run, Gate.run, Category.id_comp, one_smul, fork_there,
          Category.assoc, exchange_cancel, Category.comp_id]
    | cap y z e r =>
      subst z
      cases p with
      | here => exact .inr ⟨_,t,.id _,fork_circle t σ x _⟩
      | there _ p => exact .inr ⟨_,1,p.push_shuffle t σ,by rw [one_smul]; exact fork_head t σ x p⟩
    | under _ g =>
      rcases g.slide t x p with ⟨r,b,q,h⟩ | ⟨q,c,h⟩
      · exact .inl ⟨r,b,_,1,.first x q,by rw [one_smul]; exact h⟩
      · exact .inr ⟨_,c,q.pull_shuffle t σ,h⟩
  | @under x l m f a ih =>
    cases g with
    | stay => exact .inl ⟨_,.stay _,_,1,a.under x,by simp [Gate.run]⟩
    | cup y r =>
      refine .inl ⟨_,.cup y _,_,1,(((a.under x).under _).under _),?_⟩
      erw [Gate.run,Gate.run,one_smul,create_natural]
    | swap y z r =>
      cases a with
      | first _ p =>
        refine .inl ⟨_,.stay _,_,1,.first z (.there x p),?_⟩
        erw [Gate.run,Gate.run,one_smul,Category.id_comp,fork_there]
      | under _ a =>
        exact .inl ⟨_,.swap x z _,_,1,(a.under x).under z,by rw [one_smul]; exact exchange_natural _ _ _⟩
    | cap y z e r =>
      cases a with
      | first _ p =>
        obtain ⟨v,hv,eq⟩ := arc_close (t := t) x z e p
        exact .inr ⟨v,_,hv,eq⟩
      | under _ a =>
        exact .inl ⟨_,.cap x z e _,_,1,a,by rw [one_smul]; exact contract_natural _ _⟩
    | under _ g =>
      rcases ih g with ⟨r,b,u,c,hu,h⟩ | ⟨v,c,hv,h⟩
      · refine .inl ⟨_,.under x b,_,c,hu.under x,?_⟩
        erw [Gate.run,Gate.run,← whiskerLeft_comp,h,
          MonoidalLinear.whiskerLeft_smul,whiskerLeft_comp]
      · refine .inr ⟨_,c,hv.under x,?_⟩
        erw [Gate.run,← whiskerLeft_comp,h,MonoidalLinear.whiskerLeft_smul]

end CatLib.OrientedBrauer
