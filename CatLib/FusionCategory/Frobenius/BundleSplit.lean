/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:51:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotBundles

/-! # Isolating a selected edge in a tensor bundle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {T : Type}

namespace Bundle
open Function
variable {E : Type} [DecidableEq E] {D : E → Type}
    (Z : ∀ e, Bundle C (D e))

def port (e : E) : Bundle C (Labels D) :=
  ⟨(Z e).tag,fun x => (Z e).col (x e),fun x => (Z e).row (x e)⟩

inductive Built : Finset E → Bundle C (Labels D) → Prop where
  | empty : Built ∅ Bundle.empty
  | single (e : E) : Built {e} (port Z e)
  | prod {s t a b} : Disjoint s t → Built s a → Built t b → Built (s ∪ t) (a.prod b)

namespace Built
variable {Z} {s : Finset E} {a : Bundle C (Labels D)} {e : E}

theorem miss (h : Built Z s a) (he : e ∉ s) (x : Labels D) (i : D e) :
    a.col (update x e i) = a.col x ∧ a.row (update x e i) = a.row x := by
  induction h with
  | empty => exact ⟨rfl,rfl⟩
  | single t =>
    have hne : t ≠ e := fun h => he (by simp [h])
    simp [port,update_of_ne hne]
  | prod _ _ _ ha hb =>
    simp only [Finset.mem_union,not_or] at he
    simp [Bundle.prod,(ha he.1).1,(ha he.1).2,(hb he.2).1,(hb he.2).2]

variable [BraidedCategory C]

theorem closed (h : Built Z ∅ a) : Same a Bundle.empty := by
  generalize hs : (∅ : Finset E) = s at h
  induction h with
  | empty => exact Same.refl _
  | single t => simp at hs
  | prod _ _ _ ha hb =>
    obtain ⟨h₁,h₂⟩ := Finset.union_eq_empty.mp hs.symm
    exact ((ha h₁.symm).tensor (hb h₂.symm)).trans (Same.left _)

theorem split (h : Built Z s a) (he : e ∈ s) :
    ∃ b, Built Z (s.erase e) b ∧ Same a (b.prod (port Z e)) := by
  induction h with
  | empty => simp at he
  | single t =>
    obtain rfl := Finset.mem_singleton.mp he
    rw [Finset.erase_singleton]
    exact ⟨_,empty,(Same.left _).symm⟩
  | @prod s t a b hd ha hb ia ib =>
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨a',ha',h⟩ := ia he
      have hne : e ∉ t := Finset.disjoint_left.mp hd he
      rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hne]
      exact ⟨_,prod (hd.mono_left (Finset.erase_subset ..)) ha' hb,
        (h.tensor (.refl b)).trans ((Same.assoc _ _ _).trans
          (((Same.refl _).tensor (Same.swap _ _)).trans (Same.assoc _ _ _).symm))⟩
    · obtain ⟨b',hb',h⟩ := ib he
      have hne : e ∉ s := Finset.disjoint_right.mp hd he
      rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hne]
      exact ⟨_,prod (hd.mono_right (Finset.erase_subset ..)) ha hb',
        ((Same.refl _).tensor h).trans (Same.assoc _ _ _).symm⟩

theorem split_left (h : Built Z s a) (he : e ∈ s) :
    ∃ b, Built Z (s.erase e) b ∧ Same a ((port Z e).prod b) := by
  obtain ⟨b,hb,h'⟩ := h.split he
  exact ⟨b,hb,h'.trans (Same.swap _ _)⟩

end Built
end Bundle
end CatLib.Frobenius.Contraction
