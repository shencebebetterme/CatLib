/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/WordProblem, Garside/SummitRepresentative.
-/
module

public import CatLib.Computability.FreeGroup
public import CatLib.BraidGroup.WordProblem
public import CatLib.BraidGroup.Garside.Summit
public import CatLib.GroupTheory.Garside.Decision

@[expose] public section

/-!
# Primitive recursive equality and conjugacy of Artin words

Use the sign test for equality and the Garside summit procedure for conjugacy.
A fixed finite family of braids reduces to the Artin generators by substitution.
-/

namespace CatLib.ArtinBraid

variable {n : ℕ}

/-- Equality of Artin words is primitive recursive: the sign of the first
word times the inverse of the second vanishes exactly when they agree. -/
theorem primrecPred_mk_mk_eq (n : ℕ) :
    PrimrecPred fun p : List (Fin (n - 1) × Bool) × List (Fin (n - 1) × Bool) =>
      GroupOn.mk n (FreeGroup.mk p.1) = GroupOn.mk n (FreeGroup.mk p.2) := by
  have h : Primrec fun p : List (Fin (n - 1) × Bool) × List (Fin (n - 1) × Bool) =>
      (p.1 ++ FreeGroup.invRev p.2).map (Prod.map Fin.val id) :=
    Primrec.list_map (Primrec.list_append.comp Primrec.fst
      (FreeGroup.primrec_invRev.comp Primrec.snd))
        ((Primrec.dom_finite (Prod.map Fin.val id)).comp₂ Primrec₂.right)
  refine (Primrec.eq.comp (primrec₂_dehornoySign.comp (Primrec.const n) h)
    (Primrec.const 0)).of_eq fun p => ?_
  rw [(GroupOn.dehornoySign_spec _ (GroupOn.sigma_trichotomy n _)).1,
    GroupOn.mk_mk_append, GroupOn.mk_mk_invRev, mul_inv_eq_one]

/-- Every braid is represented by a word in the Artin generators and their inverses. -/
theorem exists_mk_mk_eq (b : GroupOn n) :
    ∃ W : List (Fin (n - 1) × Bool), GroupOn.mk n (FreeGroup.mk W) = b := by
  obtain ⟨x, rfl⟩ := GroupOn.mk_surjective n b
  obtain ⟨W, rfl⟩ := Quot.exists_rep x
  exact ⟨W, rfl⟩

/-- The word in the Artin generators obtained from a word in the letters `ι` by substituting
the word `b x` for every letter `x` and its formal inverse for the inverse letter. -/
def expandWord {ι : Type*} (b : ι → List (Fin (n - 1) × Bool)) (W : List (ι × Bool)) :
    List (Fin (n - 1) × Bool) :=
  W.flatMap fun x => if x.2 then b x.1 else FreeGroup.invRev (b x.1)

/-- Substituting words for letters computes the value of a word in a family of braids. -/
theorem lift_mk_eq_mk_expandWord {ι : Type*} (f : ι → GroupOn n)
    (b : ι → List (Fin (n - 1) × Bool)) (hb : ∀ x, GroupOn.mk n (FreeGroup.mk (b x)) = f x)
    (W : List (ι × Bool)) :
    FreeGroup.lift f (FreeGroup.mk W) = GroupOn.mk n (FreeGroup.mk (expandWord b W)) := by
  induction W with
  | nil => simp [expandWord, ← FreeGroup.one_eq_mk]
  | cons x W ih =>
    have h₁ : FreeGroup.mk (x :: W) = FreeGroup.mk [x] * FreeGroup.mk W := by
      rw [FreeGroup.mul_mk]
      rfl
    have h₂ : expandWord b (x :: W) =
        (if x.2 then b x.1 else FreeGroup.invRev (b x.1)) ++ expandWord b W := by
      simp [expandWord]
    rw [h₁, map_mul, ih, h₂, GroupOn.mk_mk_append]
    congr 1
    rcases x with ⟨i, _ | _⟩
    · simp [FreeGroup.lift_mk, ← hb i, ← FreeGroup.inv_mk]
    · simp [FreeGroup.lift_mk, ← hb i]

/-- For a finite family of braids, equality of the braids represented by two words in the
members of the family and their inverses is a primitive recursive predicate. -/
theorem primrecPred_lift_mk_eq {ι : Type*} [Primcodable ι] [Finite ι] (f : ι → GroupOn n) :
    PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      FreeGroup.lift f (FreeGroup.mk p.1) = FreeGroup.lift f (FreeGroup.mk p.2) := by
  choose b hb using fun x => exists_mk_mk_eq (f x)
  have hexp : Primrec (expandWord b) :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.dom_finite fun x : ι × Bool =>
        if x.2 then b x.1 else FreeGroup.invRev (b x.1)).comp₂ Primrec₂.right)
  exact ((primrecPred_mk_mk_eq n).comp
    (Primrec.pair (hexp.comp Primrec.fst) (hexp.comp Primrec.snd))).of_eq fun p => by
    rw [lift_mk_eq_mk_expandWord f b hb, lift_mk_eq_mk_expandWord f b hb]

/-- The braid group on `n ≥ 2` strands is a lattice for the order in which `a ≤ b` means that
`a⁻¹ * b` is a positive braid. -/
theorem exists_lattice_positiveSubmonoid (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : Lattice (GroupOn n), ∀ a b : GroupOn n,
      L.le a b ↔ a⁻¹ * b ∈ positiveSubmonoid n :=
  (summitHyp n hn).exists_lattice

/-- Conjugacy of words on the standard Artin generators is primitive recursive. -/
theorem primrecPred_word_isConj (n : ℕ) :
    PrimrecPred fun p : List (Fin (n - 1) × Bool) × List (Fin (n - 1) × Bool) =>
      IsConj (GroupOn.mk n (FreeGroup.mk p.1)) (GroupOn.mk n (FreeGroup.mk p.2)) := by
  by_cases hn : 2 ≤ n
  · exact Garside.Summit.primrecPred_isConj (φ := GroupOn.mk n) (summitHyp n hn)
      (fun _ h => h) (primrecPred_mk_mk_eq n)
  · have : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.isLt; omega⟩
    refine (primrecPred_mk_mk_eq n).of_eq fun p => ?_
    have e := Subsingleton.elim p.1 p.2
    rw [e]
    exact iff_of_true rfl (IsConj.refl _)

end CatLib.ArtinBraid
