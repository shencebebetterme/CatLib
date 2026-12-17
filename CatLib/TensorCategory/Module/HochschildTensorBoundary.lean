/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:28:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildExteriorCoherence

/-! # The Davydov–Yetter alternating sum in right-associated coordinates

The cochains are ordinary endomorphisms of tensor products, indexed here
through duality. The formula only uses the monoidal category. The outer
faces add identity tensor factors and the inner faces combine adjacent labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.Words
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
local notation "Word" => DavydovYetter.Multilinear.Word

/-- Remove the final entry of a nonempty tuple and return it separately. -/
def unsnoc {I : Type*} : (n : ℕ) → Word I (n+1) → Word I n × I
  | 0, w => (PUnit.unit,w.1)
  | n+1, w => let p := unsnoc n w.2; ((w.1,p.1),p.2)

@[simp] theorem unsnoc_snoc {I : Type*} (n : ℕ) (w : Word I n) (x : I) :
    unsnoc n (snoc n w x) = (w,x) := by
  induction n with
  | zero => cases w; rfl
  | succ n ih => simp only [snoc,unsnoc,ih]

@[simp] theorem snoc_unsnoc {I : Type*} (n : ℕ) (w : Word I (n+1)) :
    snoc n (unsnoc n w).1 (unsnoc n w).2 = w := by
  induction n with
  | zero => obtain ⟨x,⟨⟩⟩ := w; rfl
  | succ n ih => simp only [snoc,unsnoc,ih]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Endomorphisms on all tuples of a fixed length, with no naturality assumption. -/
abbrev WordEnd (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] (n : ℕ) :=
  (w : Word Cᴹᵒᵖ n) → ((wordPair n w).1 ⟶ (wordPair n w).1)

/-- The endomorphism after exposing the final slot. -/
def lastValue (n : ℕ) (b : WordEnd C n) (p : Word Cᴹᵒᵖ n × Cᴹᵒᵖ) :
    (wordPair (n+1) (snoc n p.1 p.2)).1 ⟶ (wordPair (n+1) (snoc n p.1 p.2)).1 :=
  (splitPair n p.1 p.2).hom.1 ≫ b p.1 ▷ ((unmop p.2)ᘁ : C) ≫ (splitPair n p.1 p.2).inv.1

/-- Tensor an endomorphism with the identity at the final slot. -/
def lastEnd (n : ℕ) (b : WordEnd C n) : WordEnd C (n+1) := fun w =>
  cast (congrArg (fun t => (wordPair (n+1) t).1 ⟶ (wordPair (n+1) t).1) (snoc_unsnoc n w))
    (lastValue n b (unsnoc n w))

theorem lastEnd_snoc (n : ℕ) (b : WordEnd C n) (w : Word Cᴹᵒᵖ n) (x : Cᴹᵒᵖ) :
    lastEnd n b (snoc n w x) = (splitPair n w x).hom.1 ≫ b w ▷ ((unmop x)ᘁ : C) ≫ (splitPair n w x).inv.1 := by
  have tr (p q : Word Cᴹᵒᵖ n × Cᴹᵒᵖ) (eq : p = q) : HEq (lastValue n b p) (lastValue n b q) := by
    subst q
    rfl
  exact eq_of_heq ((cast_heq _ _).trans (tr _ _ (unsnoc_snoc n w x)))

/-- Combine the two adjacent variables numbered i and i+1. -/
def innerEnd : (n : ℕ) → Fin n → WordEnd C n → WordEnd C (n+1)
  | 0, i, _ => i.elim0
  | n+1, i, b => fun w => (mergePair n i w).hom.1 ≫ b (merge n i w) ≫ (mergePair n i w).inv.1

variable [Preadditive C]

/-- The usual tensor-category differential of EGNO (7.78). -/
def tensorBoundary (n : ℕ) (b : WordEnd C n) : WordEnd C (n+1) := fun w =>
  (show (wordPair (n+1) w).1 ⟶ (wordPair (n+1) w).1 from ((unmop w.1)ᘁ : C) ◁ b w.2) - (∑ i : Fin n, ((-1 : ℤ)^i.val) • innerEnd n i b w) -
    ((-1 : ℤ)^n) • lastEnd n b w

end CatLib.InternalHochschild.Words
