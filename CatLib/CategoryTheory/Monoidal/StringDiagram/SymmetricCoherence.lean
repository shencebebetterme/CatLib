/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:13:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.SymmetricSplit
public import Mathlib.Data.List.Nodup

/-! # Symmetric coherence for words in distinct variables

Mac Lane, *Natural associativity and commutativity* (1963), §5.
Each variable can occur once, with arbitrarily many unit leaves. The
assignment to objects need not be injective. Split off one variable at a
time to reduce to coherence for words containing at most one letter.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram.StructuralPath
open CategoryTheory MonoidalCategory Boundary
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {a b : Boundary I} (c : I → C) (p q : StructuralPath I a b)

private theorem all_units (h : ∀ i ∈ a.word, Nonempty (c i ≅ 𝟙_ C)) :
    (p.iso c).hom = (q.iso c).hom := by
  classical
  let s (i : I) : Boundary I := if i ∈ a.word then .empty else .wire i
  have zero (x : Boundary I) (hx : x.word ⊆ a.word) : (x.subst s).word = [] := by
    induction x with
    | empty => rfl
    | wire i =>
      have hi := hx (show i ∈ (wire i).word by simp [word])
      simp [s, hi, Boundary.subst, word]
    | pair x y l r =>
      rw [word] at hx
      rw [Boundary.subst, word, l (fun _ hi => hx (List.mem_append.mpr (.inl hi))),
        r (fun _ hi => hx (List.mem_append.mpr (.inr hi))), List.nil_append]
  have e (i : I) : Nonempty (c i ≅ (s i).obj c) := by
    unfold s
    split
    · exact h i ‹_›
    · exact ⟨Iso.refl _⟩
  exact equal_of_subst c c s (fun i => (e i).some) p q
    (one_wire c _ _ (by rw [zero a (fun _ hx => hx)]; simp))

private def single [DecidableEq I] (i j : I) : Boundary I :=
  if i = j then .wire j else .empty

private theorem length_single [DecidableEq I] (i : I) (a : Boundary I) :
    (a.subst (single i)).word.length = a.word.count i := by
  induction a with
  | empty => rfl
  | wire j =>
    by_cases h : i = j
    · subst j; simp [single, Boundary.subst, word]
    · simp [single, Boundary.subst, word, h, Ne.symm h]
  | pair x y l r =>
    rw [Boundary.subst, word, List.length_append, l, r, word, List.count_append]

private theorem supported_on (ha : a.word.Nodup) (s : List I)
    (hs : ∀ i ∈ a.word, i ∉ s → Nonempty (c i ≅ 𝟙_ C)) :
    (p.iso c).hom = (q.iso c).hom := by
  classical
  induction s generalizing c with
  | nil => exact all_units c p q fun i hi => hs i hi (by simp)
  | cons i s ih =>
    let d (j : I) := (single i j).obj c
    let g (j : I) := if i = j then 𝟙_ C else c j
    have split (j : I) : Nonempty (c j ≅ d j ⊗ g j) := by
      by_cases h : i = j
      · simp only [d, g, single, ite_eq_left h]
        exact ⟨(ρ_ _).symm⟩
      · simp only [d, g, single, ite_eq_right h]
        exact ⟨(λ_ _).symm⟩
    apply equal_of_factors c d g (fun j => (split j).some) p q
    · apply equal_of_subst d c (single i) (fun _ => Iso.refl _) p q
      exact one_wire c _ _ ((length_single i a).le.trans (List.nodup_iff_count_le_one.mp ha i))
    · apply ih
      intro j hj hjs
      unfold g
      split
      · exact ⟨Iso.refl _⟩
      · apply hs j hj
        rw [List.mem_cons, not_or]
        exact ⟨Ne.symm ‹i ≠ j›, hjs⟩

/-- Mac Lane 5.1, sufficiency. Parallel composites of the structural maps
agree for a multilinear source word, for every assignment of its letters. -/
theorem coherence (ha : a.word.Nodup) : (p.iso c).hom = (q.iso c).hom :=
  supported_on c p q ha a.word (fun _ hi h => (h hi).elim)

end CatLib.StringDiagram.StructuralPath
