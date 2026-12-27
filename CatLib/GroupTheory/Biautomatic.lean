/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, GroupTheory/Biautomatic, GroupTheory/WordLanguages.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Chain

@[expose] public section

/-!
# Biautomatic groups

A biautomatic structure on a group consists of a finite family of generators, closed under
taking inverses, and a regular language of words in these generators that contains a word for
every element of the group, such that two words of the language stay uniformly close to each
other, letter by letter, whenever the elements that they represent differ by one generator
multiplied on the right or on the left. A group is biautomatic when it has such a structure.
The notion is due to Epstein, Cannon, Holt, Levy, Paterson and Thurston; braid groups are the
motivating example.

## Main definitions

* `Group.WordDistLE π k x y`: the elements `x` and `y` are at distance at most `k` in the word
  metric of the generators `π`.
* `Group.IsBiautomaticStructure π L`: the language `L` is a biautomatic structure on the group
  for the family of generators `π`.
* `Group.IsBiautomatic G`: the group `G` has a biautomatic structure.

A word is a list of indices `w : List (Fin m)`; it represents the product `(w.map π).prod` of
the corresponding generators, and its prefix of length `t` is `w.take t`, which is `w` itself
as soon as `t` is at least the length of `w`.
-/

namespace Group

variable {G : Type*} [Group G]

/-- The elements `x` and `y` of the group are at distance at most `k` for the generators
`π 0, …, π (m - 1)`: `y` is the product of `x` and at most `k` generators. -/
def WordDistLE {m : ℕ} (π : Fin m → G) (k : ℕ) (x y : G) : Prop :=
  ∃ r : List (Fin m), r.length ≤ k ∧ x * (r.map π).prod = y

/-- The language `L` of words in the generators `π 0, …, π (m - 1)` is a biautomatic structure
on the group `G`: the family `π` is closed under taking inverses; `L` is a regular language;
every element of `G` is represented by a word of `L`; and there is a constant `k` with the
two-sided fellow traveller property. Namely, let `w` and `v` be words of `L` representing `x`
and `y`, and let `g` be `1` or a generator. If `x * g = y`, then for every `t` the elements
represented by the prefixes of length `t` of `w` and of `v` are at distance at most `k`; if
`g * x = y`, then for every `t` the product of `g` with the element represented by the prefix
of length `t` of `w` and the element represented by the prefix of length `t` of `v` are at
distance at most `k`.

-/
def IsBiautomaticStructure {m : ℕ} (π : Fin m → G) (L : Language (Fin m)) : Prop :=
  (∀ a : Fin m, ∃ b : Fin m, π b = (π a)⁻¹) ∧ L.IsRegular ∧
    (∀ x : G, ∃ w ∈ L, (w.map π).prod = x) ∧
    ∃ k : ℕ, ∀ w ∈ L, ∀ v ∈ L, ∀ g ∈ insert (1 : G) (Set.range π),
      ((w.map π).prod * g = (v.map π).prod → ∀ t : ℕ,
        WordDistLE π k ((w.take t).map π).prod ((v.take t).map π).prod) ∧
      (g * (w.map π).prod = (v.map π).prod → ∀ t : ℕ,
        WordDistLE π k (g * ((w.take t).map π).prod) ((v.take t).map π).prod)

variable (G) in
/-- The group `G` is biautomatic: it has a biautomatic structure, that is, a finite family of
generators closed under taking inverses together with a regular language of words in them that
represents every element and has the two-sided fellow traveller property.

-/
def IsBiautomatic : Prop :=
  ∃ (m : ℕ) (π : Fin m → G) (L : Language (Fin m)), IsBiautomaticStructure π L

end Group

namespace Language

section Chain

variable {α : Type*}

open Classical in
/-- The automaton that accepts the words whose letters satisfy `F` and whose pairs of
neighbouring letters are related by `R`. The state `none` is a rejecting sink, `some none` is
the initial state, and `some (some b)` is reached after reading a word with last letter `b`
that has not been rejected. -/
noncomputable def chainDFA (R : α → α → Prop) (F : α → Prop) : DFA α (Option (Option α)) where
  step s a :=
    match s with
    | none => none
    | some none => if F a then some (some a) else none
    | some (some b) => if R b a ∧ F a then some (some a) else none
  start := some none
  accept := {s | s ≠ none}

/-- The sink is never left. -/
theorem chainDFA_evalFrom_none (R : α → α → Prop) (F : α → Prop) (w : List α) :
    (chainDFA R F).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    exact ih

/-- From the state of the letter `b`, a word is not rejected exactly when `b` followed by the
word is a chain for `R` and the letters of the word satisfy `F`. -/
theorem chainDFA_evalFrom_some_some (R : α → α → Prop) (F : α → Prop) (b : α) (w : List α) :
    (chainDFA R F).evalFrom (some (some b)) w ≠ none ↔
      (b :: w).IsChain R ∧ ∀ a ∈ w, F a := by
  induction w generalizing b with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    by_cases hba : R b a ∧ F a
    · have hstep : (chainDFA R F).step (some (some b)) a = some (some a) := ite_eq_left hba
      rw [hstep, ih a, List.isChain_cons_cons, List.forall_mem_cons]
      tauto
    · have hstep : (chainDFA R F).step (some (some b)) a = none := ite_eq_right hba
      rw [hstep, chainDFA_evalFrom_none, List.isChain_cons_cons, List.forall_mem_cons]
      tauto

/-- A word is accepted by `chainDFA R F` exactly when it is a chain for `R` and its letters
satisfy `F`. -/
theorem mem_accepts_chainDFA (R : α → α → Prop) (F : α → Prop) (w : List α) :
    w ∈ (chainDFA R F).accepts ↔ w.IsChain R ∧ ∀ a ∈ w, F a := by
  change (chainDFA R F).evalFrom (some none) w ≠ none ↔ _
  cases w with
  | nil => simp
  | cons a w =>
    rw [DFA.evalFrom_cons]
    by_cases ha : F a
    · have hstep : (chainDFA R F).step (some none) a = some (some a) := ite_eq_left ha
      rw [hstep, chainDFA_evalFrom_some_some, List.forall_mem_cons]
      tauto
    · have hstep : (chainDFA R F).step (some none) a = none := ite_eq_right ha
      rw [hstep, chainDFA_evalFrom_none, List.forall_mem_cons]
      tauto

/-- **Local languages over a finite alphabet are regular.** -/
theorem isRegular_setOf_isChain [Fintype α] (R : α → α → Prop) (F : α → Prop) :
    Language.IsRegular ({w : List α | w.IsChain R ∧ ∀ a ∈ w, F a} : Set (List α)) :=
  Language.isRegular_iff.2 ⟨Option (Option α), inferInstance, chainDFA R F,
    Set.ext (mem_accepts_chainDFA R F)⟩

end Chain

end Language
