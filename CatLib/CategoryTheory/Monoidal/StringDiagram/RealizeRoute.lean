/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:28:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.WireRouting
public import Mathlib.Data.List.Perm.Basic

/-! # Realizing permutations by structural paths

Assign a different letter to each occurrence. Adjacent crossings realize
the resulting permutation of lists. Forget the marking while retaining
the permutation of occurrences.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open Boundary
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} {a b : Boundary I}

/-- Rebracketing uses the derived right identity in the symmetric calculus. -/
def Move.symmetric : {x y : Boundary I} → Move I x y → StructuralPath I x y
  | _, _, .refl _ => .refl _
  | _, _, .assoc _ _ _ => .assoc _ _ _
  | _, _, .left _ => .left _
  | _, _, .right _ => .right _
  | _, _, .symm p => .symm p.symmetric
  | _, _, .trans p q => .trans p.symmetric q.symmetric
  | _, _, .pair p q => .pair p.symmetric q.symmetric

namespace StructuralPath

private theorem flat_perm {s t : List I} (h : s.Perm t) :
    Nonempty (StructuralPath I (flat s) (flat t)) := by
  induction h with
  | nil => exact ⟨.refl _⟩
  | cons i _ ih =>
    obtain ⟨p⟩ := ih
    exact ⟨.pair (.refl (.wire i)) p⟩
  | swap i j s =>
    exact ⟨.trans (.symm (.assoc (.wire j) (.wire i) (flat s)))
      (.trans (.pair (.swap _ _) (.refl _)) (.assoc _ _ _))⟩
  | trans _ _ ih jh =>
    obtain ⟨p⟩ := ih
    obtain ⟨q⟩ := jh
    exact ⟨p.trans q⟩

/-- A structural path exists precisely for permutations of the flattened words. -/
theorem nonempty_iff : Nonempty (StructuralPath I a b) ↔ a.word.Perm b.word := by
  refine ⟨fun ⟨p⟩ => p.perm, fun h => ?_⟩
  obtain ⟨p⟩ := flat_perm h
  exact ⟨(Move.flatten a).symmetric.trans (p.trans (Move.flatten b).symmetric.symm)⟩

private theorem mem {f : a.Port → J} (i : a.Port) : f i ∈ (a.paint f).word := by
  induction a with
  | empty => exact Empty.elim i
  | wire =>
    change Unit at i
    cases i
    exact List.mem_singleton.mpr rfl
  | pair a b ih jh =>
    rw [paint, word, List.mem_append]
    change a.Port ⊕ b.Port at i
    cases i with
    | inl i => exact .inl (ih (f := f ∘ Sum.inl) i)
    | inr i => exact .inr (jh (f := f ∘ Sum.inr) i)

variable (d : J → I)

/-- Retain the old letter at each port after applying a map of alphabets. -/
private def old : (x : Boundary J) → (x.subst (wire ∘ d)).Port → J
  | .empty => Empty.elim
  | .wire j => fun _ => j
  | .pair x y => Sum.elim (old x) (old y)

private theorem old_route {x y : Boundary J} (q : StructuralPath J x y)
    (i : (y.subst (wire ∘ d)).Port) :
    old d x ((q.subst (wire ∘ d)).route i) = old d y i := by
  induction q with
  | refl | left => rfl
  | assoc x y z =>
    change (x.subst _).Port ⊕ (y.subst _).Port ⊕ (z.subst _).Port at i
    rcases i with _ | (_ | _) <;> rfl
  | swap x y =>
    change (y.subst _).Port ⊕ (x.subst _).Port at i
    cases i <;> rfl
  | symm p ih =>
    simpa only [subst, route, Equiv.apply_symm_apply] using
      (ih ((p.subst (wire ∘ d)).route.symm i)).symm
  | trans p q ih jh => exact (ih _).trans (jh _)
  | @pair x y z w p q ih jh =>
    change (y.subst _).Port ⊕ (w.subst _).Port at i
    cases i with
    | inl i => exact ih i
    | inr i => exact jh i

private abbrev Tagged (I J : Type*) := Σ x : Boundary I, x.Port → J

private def tags (x : Boundary J) : Tagged I J :=
  ⟨x.subst (wire ∘ d), old d x⟩

private def join (x y : Tagged I J) : Tagged I J :=
  ⟨x.1 ⋆ᵇ y.1, Sum.elim x.2 y.2⟩

private theorem tags_paint {f : a.Port → J} (h : ∀ i, d (f i) = a.letter i) :
    tags d (a.paint f) = ⟨a, f⟩ := by
  induction a with
  | empty =>
    have e : (Empty.elim : Empty → J) = f := by funext i; exact Empty.elim i
    exact congrArg (Sigma.mk (.empty : Boundary I)) e
  | wire j =>
    change (⟨.wire (d (f ())), fun _ => f ()⟩ : Tagged I J) = ⟨.wire j, f⟩
    rw [show d (f ()) = j from h ()]
    rfl
  | pair a b ih jh =>
    change join (tags d (a.paint (f ∘ Sum.inl))) (tags d (b.paint (f ∘ Sum.inr))) = _
    rw [ih (f := f ∘ Sum.inl) (fun i => h (.inl i)), jh (f := f ∘ Sum.inr) (fun i => h (.inr i))]
    apply congrArg (Sigma.mk (a ⋆ᵇ b))
    funext i
    change a.Port ⊕ b.Port at i
    cases i <;> rfl

private def connects (x y : Tagged I J) : Prop :=
  ∃ p : StructuralPath I x.1 y.1, ∀ i, x.2 (p.route i) = y.2 i

private theorem connects_tags {x y : Boundary J} (p : StructuralPath J x y) :
    connects (tags d x) (tags d y) :=
  ⟨p.subst (wire ∘ d), old_route d p⟩

/-- Every label-preserving bijection of ports is realized, including
permutations interchanging two occurrences of the same letter. -/
theorem exists_route (r : b.Port ≃ a.Port) (h : ∀ i, a.letter (r i) = b.letter i) :
    ∃ p : StructuralPath I a b, p.route = r := by
  have e : (a.paint id).word.Perm (b.paint r).word := by
    apply (List.perm_ext_iff_of_nodup (a.nodup_paint Function.injective_id)
      (b.nodup_paint r.injective)).mpr
    intro i
    exact ⟨fun _ => by simpa only [Equiv.apply_symm_apply] using
      (mem (a := b) (f := r) (r.symm i)), fun _ => mem (f := id) i⟩
  obtain ⟨p⟩ := nonempty_iff.mpr e
  have k := connects_tags a.letter p
  rw [tags_paint a.letter (a := a) (f := id) (fun _ => rfl),
    tags_paint a.letter (a := b) (f := r) h] at k
  obtain ⟨q, hq⟩ := k
  exact ⟨q, Equiv.ext hq⟩

end StructuralPath
end CatLib.StringDiagram
