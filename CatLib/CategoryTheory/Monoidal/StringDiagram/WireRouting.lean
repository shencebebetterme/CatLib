/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:14:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.SymmetricCoherence

/-! # Input positions of a symmetric structural path

An occurrence of a letter is a separate port, regardless of repetitions.
The routing of a path identifies each output port with its input port.
-/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Boundary
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*}

namespace Boundary

/-- Occurrences of letters in a bracketed word. Unit leaves have no ports. -/
def Port : Boundary I → Type
  | .empty => Empty
  | .wire _ => Unit
  | .pair a b => a.Port ⊕ b.Port

/-- Read the letter at an occurrence. -/
def letter : (a : Boundary I) → a.Port → I
  | .empty => Empty.elim
  | .wire i => fun _ => i
  | .pair a b => Sum.elim a.letter b.letter

/-- Give each occurrence its own new label. -/
def paint : (a : Boundary I) → (a.Port → J) → Boundary J
  | .empty, _ => .empty
  | .wire _, f => .wire (f ())
  | .pair a b, f => a.paint (f ∘ Sum.inl) ⋆ᵇ b.paint (f ∘ Sum.inr)

theorem mem_paint {a : Boundary I} {f : a.Port → J} {j : J}
    (h : j ∈ (a.paint f).word) : ∃ i, f i = j := by
  induction a with
  | empty => simp [paint, word] at h
  | wire => exact ⟨(), (List.mem_singleton.mp h).symm⟩
  | pair a b ih jh =>
    rw [paint, word, List.mem_append] at h
    rcases h with l | r
    · obtain ⟨i, hi⟩ := ih l
      exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := jh r
      exact ⟨.inr i, hi⟩

theorem nodup_paint (a : Boundary I) {f : a.Port → J} (hf : Function.Injective f) :
    (a.paint f).word.Nodup := by
  induction a with
  | empty | wire => simp [paint, word]
  | pair a b ih jh =>
    rw [paint, word, List.nodup_append]
    refine ⟨ih (hf.comp Sum.inl_injective), jh (hf.comp Sum.inr_injective), ?_⟩
    intro x hx y hy e
    obtain ⟨i, rfl⟩ := mem_paint hx
    obtain ⟨j, rfl⟩ := mem_paint hy
    cases hf e

theorem obj_paint {C : Type*} [Category* C] [MonoidalCategory C] (a : Boundary I)
    (c : I → C) (d : J → C) {f : a.Port → J} (h : ∀ i, d (f i) = c (a.letter i)) :
    (a.paint f).obj d = a.obj c := by
  induction a with
  | empty => rfl
  | wire => exact h ()
  | pair a b ih jh =>
    exact congrArg₂ (· ⊗ ·) (ih (f := f ∘ Sum.inl) fun i => h (.inl i))
      (jh (f := f ∘ Sum.inr) fun i => h (.inr i))

end Boundary

namespace StructuralPath

/-- The permutation of occurrences, written from outputs to inputs. -/
def route : {a b : Boundary I} → StructuralPath I a b → (b.Port ≃ a.Port)
  | _, _, .refl _ => Equiv.refl _
  | _, _, .assoc x y z => (Equiv.sumAssoc x.Port y.Port z.Port).symm
  | _, _, .left a => (Equiv.emptySum Empty a.Port).symm
  | _, _, .swap x y => Equiv.sumComm y.Port x.Port
  | _, _, .symm p => (route p).symm
  | _, _, .trans p q => (route q).trans (route p)
  | _, _, .pair p q => Equiv.sumCongr (route p) (route q)

variable {a b : Boundary I}

/-- Each wire retains its label. -/
theorem letter_route (p : StructuralPath I a b) (i : b.Port) :
    a.letter (p.route i) = b.letter i := by
  induction p with
  | refl | left => rfl
  | assoc x y z =>
    change x.Port ⊕ y.Port ⊕ z.Port at i
    rcases i with _ | (_ | _) <;> rfl
  | swap x y =>
    change y.Port ⊕ x.Port at i
    cases i <;> rfl
  | symm p ih =>
    simpa only [route, Equiv.apply_symm_apply] using (ih (p.route.symm i)).symm
  | trans p q ih jh => exact (ih _).trans (jh _)
  | @pair x y d e p q ih jh =>
    change y.Port ⊕ e.Port at i
    cases i with
    | inl i => exact ih i
    | inr i => exact jh i

end StructuralPath
end CatLib.StringDiagram
