/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:36:05 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ArcShuffle
public import CatLib.RepresentationTheory.OrientedBrauer.Gate

/-! # Straightening elementary moves on the cup basis

An elementary move takes a matched diagram to a scalar multiple
of another matched diagram. The proof proceeds by the length of
the input row. Joining distinct arcs reduces to a permutation of
the smaller matching obtained by removing one arc.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u
variable {k : Type u} [CommRing k] {t : k} {σ : Option k}
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "M" => Matching (dualColor σ)

variable {l m n : List Bool}

/-- The effect of a row operation on single matchings. -/
def Straightens (f : w l ⟶ w m) : Prop :=
  ∀ a : M l, ∃ (b : M m) (c : k), a.value t σ ≫ f = c • b.value t σ

theorem Straightens.comp {f : w l ⟶ w m} {g : w m ⟶ w n}
    (h : Straightens f) (e : Straightens g) : Straightens (f ≫ g) := by
  intro a
  obtain ⟨b,c,eq⟩ := h a
  obtain ⟨d,r,eq'⟩ := e b
  exact ⟨d,c*r,by rw [← Category.assoc,eq,Linear.smul_comp,eq',mul_smul]⟩

/-- A sequence of length-preserving moves. -/
inductive Shuffle : ∀ {l m}, (w l ⟶ w m) → Prop
  | id (l : List Bool) : Shuffle (𝟙 (w l))
  | step {l m : List Bool} (g : Gate σ l m) (h : l.length = m.length) : Shuffle (g.run t)
  | comp {l m n : List Bool} {f : w l ⟶ w m} {g : w m ⟶ w n} :
      Shuffle f → Shuffle g → Shuffle (f ≫ g)

theorem Shuffle.length {f : w l ⟶ w m} (h : Shuffle f) : l.length = m.length := by
  induction h with
  | id => rfl
  | step _ h => exact h
  | comp _ _ h g => exact h.trans g

theorem Shuffle.under (x : Bool) {f : w l ⟶ w m} (h : Shuffle f) :
    Shuffle (l := x :: l) (m := x :: m) (V x ◁ f) := by
  induction h with
  | id l =>
    rw [whiskerLeft_id]
    exact .id _
  | step g e => exact .step (.under x g) (by simp [e])
  | comp _ _ h g => rw [whiskerLeft_comp]; exact h.comp g

variable (t σ) in
theorem Insert.push_shuffle {x : Bool} (p : Insert x l m) :
    Shuffle (l := x :: l) (p.push t σ) := by
  induction p with
  | here => exact .id _
  | there y p h => exact (.comp (.step (.swap x y _) rfl) (h.under y))

variable (t σ) in
theorem Insert.pull_shuffle {x : Bool} (p : Insert x l m) :
    Shuffle (m := x :: l) (p.pull t σ) := by
  induction p with
  | here => exact .id _
  | @there y l m p h => exact (.comp (h.under y) (.step (σ := σ) (t := t) (.swap y x l) rfl))

theorem Shuffle.straightens {f : w l ⟶ w m} (h : Shuffle f) {d : Nat} (lt : l.length < d)
    (ih : ∀ {r s : List Bool}, r.length < d → ∀ g : Gate σ r s, Straightens (g.run t)) :
    Straightens f := by
  induction h with
  | id => exact fun a => ⟨a,1,by rw [Category.comp_id,one_smul]⟩
  | step g _ => exact ih lt g
  | comp a _ i j => exact (i lt).comp (j (a.length ▸ lt))

variable (t) in
private theorem inserted {x y : Bool} (h : y = dualColor σ x) (a : M l) :
    ∃ b : M (x :: y :: l), b.value t σ =
      a.value t σ ≫ create (pair t σ h).coevaluation' (w l) := by
  subst y
  exact ⟨.pair x (.here _) a,by rw [Matching.value,fork_here]⟩

/-- The value of each elementary gate on the canonical spanning family. -/
theorem Gate.straightens (t : k) (g : Gate σ l m) : Straightens (g.run t) := by
  suffices ∀ d : Nat, ∀ {r s : List Bool}, r.length < d →
      ∀ e : Gate σ r s, Straightens (e.run t) from this _ (Nat.lt_succ_self _) g
  intro d
  induction d with
  | zero => intro r s lt; omega
  | succ d ih =>
    intro r s lt e a
    cases e with
    | stay => exact ⟨a,1,by rw [run,Category.comp_id,one_smul]⟩
    | cup x r =>
      exact ⟨.pair x (.here _) a,1,by rw [run,Matching.value,fork_here,one_smul]⟩
    | cap x y h r =>
      subst y
      cases a with
      | pair _ p b =>
        cases p with
        | here =>
          exact ⟨b,t,by rw [run,Matching.value,Category.assoc,fork_circle,
            Linear.comp_smul,Category.comp_id]⟩
        | there _ q =>
          have len := q.length
          simp only [List.length_cons] at lt
          rw [run, Matching.value, Category.assoc, fork_head]
          exact ((q.push_shuffle t σ).straightens (d := d)
            (by simp only [List.length_cons]; omega) ih) b
    | swap x y r =>
      cases a with
      | pair _ p b =>
        cases p with
        | here =>
          obtain ⟨c,h⟩ := inserted t (dualColor_eq σ (x := x) rfl) b
          exact ⟨c,σ.getD 1,by rw [run,Matching.value,Category.assoc,fork_transpose,
            Linear.comp_smul,h]⟩
        | there _ p =>
          cases b with
          | pair _ q c =>
            obtain ⟨z,a',b',h⟩ := fork_shuffle t σ y x q p
            refine ⟨.pair y (.there x b') (.pair x a' c),1,?_⟩
            simp only [run,Matching.value,Category.assoc,one_smul]
            rw [fork_there,Category.assoc,exchange_cancel]
            erw [Category.comp_id]
            rw [h]
    | under x g =>
      cases a with
      | pair _ p b =>
        have len := p.length
        simp only [List.length_cons] at lt
        rw [run,Matching.value,Category.assoc]
        rcases g.slide t x p with ⟨r,a',q,h⟩ | ⟨q,c,h⟩
        · obtain ⟨b',c,hb⟩ := ih (by omega) a' b
          exact ⟨.pair x q b',c,by rw [h,← Category.assoc,hb,Linear.smul_comp,
            Matching.value]⟩
        · obtain ⟨b',r,hr⟩ := (q.pull_shuffle t σ).straightens (d := d)
            (by omega) ih b
          exact ⟨b',c*r,by rw [h,Linear.comp_smul,hr,mul_smul]⟩

end CatLib.OrientedBrauer
