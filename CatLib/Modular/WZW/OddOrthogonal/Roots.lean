/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:28:16 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Evaluation

/-! # The short and long positive roots of type B -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType RootPairing QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Fin n → ℤ
local notation "R" => DynkinType.rootPairing (B n hn) ℝ
local notation "U" => spinNode hn

local notation "J" => Bool × Fin n

theorem occurs_eps (j : Fin n) : Occurs hn (eps j) := by
  suffices ∀ m : ℕ, ∀ i : Fin n, n ≤ i.val + m → Occurs hn (eps i) from this n j (by omega)
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    by_cases h : i.val+1 = n
    · rw [eps_last hn i h]
      exact occurs_cartan hn _
    let l : Fin n := ⟨i.val+1,by omega⟩
    have he := (ih l (by dsimp [l];omega)).reflect hn i
    rw [show eps l i = -1 by simp [l,eps,Fin.ext_iff],neg_one_smul,sub_neg_eq_add,
      eps_step hn i l rfl] at he
    exact he

theorem occurs_sub (i j : Fin n) (h : i < j) : Occurs hn (eps i - eps j) := by
  suffices ∀ m : ℕ, ∀ l : Fin n, l < j → j.val ≤ l.val + m →
      Occurs hn (eps l - eps j) from this n i h (by omega)
  intro m
  induction m with
  | zero => intro l h e; omega
  | succ m ih =>
    intro l hl e
    by_cases d : l.val+1 = j.val
    · rw [← eps_step hn l j d,add_sub_cancel_left]
      exact occurs_cartan hn _
    have lt : l.val < n := l.isLt
    let u : Fin n := ⟨l.val+1,by omega⟩
    have he := (ih u (by simp only [Fin.lt_def,u];omega) (by dsimp [u];omega)).reflect hn l
    rw [Pi.sub_apply,show eps u l = -1 by simp [u,eps,Fin.ext_iff],
      show eps j l = 0 by simp [eps,hl.ne',Ne.symm d],
      sub_zero,neg_one_smul,sub_neg_eq_add,sub_add_eq_add_sub,eps_step hn l u rfl] at he
    exact he

theorem occurs_add (i j : Fin n) (h : i < j) : Occurs hn (eps i + eps j) := by
  suffices ∀ m : ℕ, ∀ l : Fin n, i < l → n ≤ l.val + m →
      Occurs hn (eps i + eps l) from this n j h (by omega)
  intro m
  induction m with
  | zero => intro l h e; omega
  | succ m ih =>
    intro l hl e
    have eq : eps i l = 0 := by simp [eps,hl.ne,show i.val ≠ l.val+1 by omega]
    by_cases d : l.val+1 = n
    · have he := (occurs_sub hn i l hl).reflect hn l
      rw [Pi.sub_apply,eq,show eps l l = 2 by simp [eps,d,l.isLt.ne],
        zero_sub,neg_smul,sub_neg_eq_add,← eps_last hn l d,two_smul,← add_assoc,
        sub_add_cancel] at he
      exact he
    have lt : l.val < n := l.isLt
    let u : Fin n := ⟨l.val+1,by omega⟩
    have he := (ih u (by simp only [Fin.lt_def,u];omega) (by dsimp [u];omega)).reflect hn l
    rw [Pi.add_apply,eq,zero_add,show eps u l = -1 by simp [u,eps,Fin.ext_iff],
      neg_one_smul,sub_neg_eq_add,add_assoc,eps_step hn l u rfl] at he
    exact he

def shape (x : L) : Prop :=
  (∃ a : J, x = step a) ∨ (∃ a b : J, a.2 ≠ b.2 ∧ x = step a + step b)

theorem pos_shape (i : (T).PositiveRoot) : shape ((T).rootDegree i.val) := by
  refine RootPairing.Base.IsPos.induction_on_reflect i.property
    (p := fun j => shape ((T).rootDegree j)) ?_ ?_
  · intro j hj
    obtain ⟨l,hl⟩ := ((T).simpleIndex ℝ).surjective ⟨j,hj⟩
    rw [← show ((T).simpleIndex ℝ l).val = j from congrArg Subtype.val hl, rootDegree_simple]
    by_cases e : l.val+1 = n
    · exact .inl ⟨(true,l),(eps_last hn l e).symm⟩
    have lt : l.val < n := l.isLt
    let u : Fin n := ⟨l.val+1,by omega⟩
    refine .inr ⟨(true,l),(false,u),show l ≠ u by simp [u,Fin.ext_iff],?_⟩
    change _ = eps l + -eps u
    rw [← eps_step hn l u rfl]
    abel
  · intro a j ha hj
    obtain ⟨l,hl⟩ := ((T).simpleIndex ℝ).surjective ⟨j,hj⟩
    rw [← show ((T).simpleIndex ℝ l).val = j from congrArg Subtype.val hl,
      ← (T).rootDegree_reflect 0 l a]
    rcases ha with ⟨b,hb⟩|⟨b,c,h,hbc⟩
    · rw [hb]
      exact .inl (reflect_step hn l b)
    obtain ⟨⟨s,u⟩,e⟩ := reflect_step hn l b
    obtain ⟨⟨t,v⟩,f⟩ := reflect_step hn l c
    refine .inr ⟨(s,u),(t,v),?_,?_⟩
    · change u ≠ v
      rintro rfl
      have inj := Function.Involutive.injective
        (reflectedDegree_twice (D := (T).quantumDatum 0) l)
      by_cases d : s = t
      · subst t
        exact h (congrArg Prod.snd (step_injective (inj (e.trans f.symm))))
      have neg : step (s,u) = -step (t,u) := by cases s <;> cases t <;> simp_all only [step] <;> simp
      have eq : step b = step (!c.1,c.2) := by
        apply inj
        rw [e,neg,← f]
        rcases c with ⟨_|_,c⟩ <;> ext m <;> simp [step,reflectedDegree,sub_eq_add_neg,add_comm]
      have bad := congrArg Prod.snd (step_injective eq)
      exact h bad
    · rw [hbc,← e,← f]
      ext m
      simp [reflectedDegree,add_mul]
      ring

/-- Orthogonal coordinates with the first nonzero coefficient positive. -/
inductive Direction (n : ℕ) where
  | short (i : Fin n)
  | long (i j : Fin n) (h : i < j) (plus : Bool)

namespace Direction

def degree : Direction n → (L)
  | short i => eps i
  | long i j _ s => eps i + step (s,j)

include hn in
theorem injective : Function.Injective (degree (n := n)) := by
  intro a b h
  have e (i : Fin n) := congrArg (doubled i) h
  cases a with
  | short i =>
    have ei := e i
    cases b with
    | short j => simp [degree,doubled_eps hn] at ei; grind
    | long k l hkl t =>
      have ek := e k
      have el := e l
      cases t <;> simp [degree,step,doubled_eps hn] at ei ek el <;> grind
  | long i j hij s =>
    have ei := e i
    have ej := e j
    cases b with
    | short k =>
      cases s <;> simp [degree,step,doubled_eps hn] at ei ej <;> grind
    | long k l hkl t =>
      have ek := e k
      have el := e l
      cases s <;> cases t <;> simp [degree,step,doubled_eps hn] at ei ej ek el <;> grind

theorem realized (d : Direction n) : ∃ i : (T).PositiveRoot, (T).rootDegree i.val = d.degree := by
  have bound (i : Fin n) : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  cases d with
  | short i =>
    apply Occurs.positive hn (occurs_eps hn i)
    rw [eval_eps]
    linarith [bound i]
  | long i j hij s =>
    have gt : (i.val:ℝ) < j.val := by exact_mod_cast hij
    cases s
    · simp only [degree,step,Bool.false_eq_true,↓reduceIte,← sub_eq_add_neg]
      apply Occurs.positive hn (occurs_sub hn i j hij)
      rw [map_sub,eval_eps,eval_eps]
      linarith
    · apply Occurs.positive hn (occurs_add hn i j hij)
      rw [map_add,eval_eps,eval_eps]
      linarith [bound j]

theorem exhaustive (r : (T).PositiveRoot) : ∃ d : Direction n, (T).rootDegree r.val = d.degree := by
  have bound (i : Fin n) : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have pos : 0 < atVacuum hn 0 ((T).rootDegree r.val) := by
    rw [atVacuum,← evaluate_root]
    exact ((Weight.vacuum (T) 0).rootValue_mem r).1
  have aux (i j : Fin n) (h : i < j) (s t : Bool)
      (e : (T).rootDegree r.val = step (s,i) + step (t,j)) :
      ∃ d : Direction n, (T).rootDegree r.val = d.degree := by
    cases s
    · have gt : (i.val:ℝ) < j.val := by exact_mod_cast h
      cases t <;> simp [e,step,eval_eps hn] at pos
      · linarith [bound j]
      · exact (h.not_gt pos).elim
    · exact ⟨long i j h t,e⟩
  rcases pos_shape hn r with ⟨⟨_|_,i⟩,e⟩|⟨⟨s,i⟩,⟨t,j⟩,h,e⟩
  · simp [e,step,eval_eps hn] at pos
    linarith [bound i]
  · exact ⟨short i,e⟩
  · rcases lt_or_gt_of_ne (show i ≠ j from h) with h|h
    · exact aux i j h s t e
    · exact aux j i h t s (e.trans (add_comm _ _))

def equiv : Direction n ≃ (T).PositiveRoot :=
  Equiv.ofBijective (fun d => (realized hn d).choose) (by
    constructor
    · intro a b e
      change (realized hn a).choose = (realized hn b).choose at e
      apply injective hn
      rw [← (realized hn a).choose_spec, ← (realized hn b).choose_spec, e]
    · intro r
      obtain ⟨d,hd⟩ := exhaustive hn r
      exact ⟨d,Subtype.ext (degree_injective _ ((realized hn d).choose_spec.trans hd.symm))⟩)

theorem value (d : Direction n) (k : ℕ) :
    (Weight.vacuum (T) k).rootValue (equiv hn d) = atVacuum hn k d.degree := by
  rw [Weight.rootValue,evaluate_root,show (T).rootDegree (equiv hn d).val = d.degree from
    (realized hn d).choose_spec]
  rfl

end Direction

end CatLib.WZW.TypeB
