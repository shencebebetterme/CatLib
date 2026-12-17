/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:55:44 +08:00
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

/-! # Coherence for flattening by sewing

Removing an internal edge of a parenthesized tensor word has the form
`G⁻¹ ≫ G'` on represented blocks. Commutation for nested and disjoint
pairs of edges reduces arbitrary sequences to the same map.
-/
@[expose] public section
namespace CatLib.ModularFunctor.Sewing
open CategoryTheory

variable {C : Type*} [Category* C]

/-- Change the interpretation of one side of a cut before sewing back. -/
def changeCut {X Y A : C} (G : A ≅ X) (G' : A ≅ Y) : X ⟶ Y := G.inv ≫ G'.hom

/-- The triangle comparing flattening then unit deletion with deletion
inside the subword. In a simultaneous two-cut presentation `W`, the maps
`i,j,l` perform the first sewing. The three hypotheses equate the two
orders of sewing to the source, intermediate word, and common target. -/
theorem deleteUnit {X Y Z A B D W : C}
    (x : A ≅ X) (y : A ≅ Y) (y' : B ≅ Y) (z : B ≅ Z) (x' : D ≅ X) (z' : D ≅ Z)
    (i : W ≅ A) (j : W ≅ B) (l : W ≅ D)
    (hx : i.hom ≫ x.hom = l.hom ≫ x'.hom)
    (hy : i.hom ≫ y.hom = j.hom ≫ y'.hom)
    (hz : j.hom ≫ z.hom = l.hom ≫ z'.hom) :
    changeCut x y ≫ changeCut y' z = changeCut x' z' := by
  apply (cancel_epi (i.hom ≫ x.hom)).mp
  conv_rhs => rw [hx]
  simp only [changeCut, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, hy, Category.assoc, Iso.hom_inv_id_assoc, hz]

variable {ι : Type*} [DecidableEq ι] (D : Finset ι → C)

/-- Remove a single internal edge by a change of sewing presentation. -/
abbrev Step := ∀ (s : Finset ι) (i : ι), i ∈ s → (D s ⟶ D (s.erase i))

variable {D} (f : Step D)

/-- The maps obtained by successive flattenings, ending with the flat word. -/
inductive Composite : (s : Finset ι) → (D s ⟶ D ∅) → Prop where
  | nil : Composite ∅ (𝟙 _)
  | cons {s : Finset ι} (i : ι) (hi : i ∈ s) {q : D (s.erase i) ⟶ D ∅}
      (tail : Composite (s.erase i) q) : Composite s (f s i hi ≫ q)

private theorem flatten_exists (s : Finset ι) : ∃ q, Composite f s q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .nil⟩
  | @insert i s hi ih =>
    have h : ∃ q, Composite f ((insert i s).erase i) q := by
      rwa [Finset.erase_insert hi]
    obtain ⟨q,hq⟩ := h
    exact ⟨_, .cons i (Finset.mem_insert_self _ _) hq⟩

private theorem transportComposite {s t : Finset ι} (h : s = t)
    {q : D t ⟶ D ∅} (hq : Composite f t q) :
    Composite f s (eqToHom (congrArg D h) ≫ q) := by
  subst s
  simpa using hq

/-- Local commutation suffices for arbitrary parenthesis depth and arity.
Every pair of different cuts has a common reduct obtained by erasing both.
The local hypothesis can be checked separately on nested and disjoint cuts. -/
theorem flatten_unique
    (square : ∀ s i j (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j),
      f s i hi ≫ f (s.erase i) j (Finset.mem_erase.mpr ⟨hne.symm,hj⟩) =
      f s j hj ≫ f (s.erase j) i (Finset.mem_erase.mpr ⟨hne,hi⟩) ≫
        eqToHom (congrArg D Finset.erase_right_comm))
    {s : Finset ι} {u v : D s ⟶ D ∅} (hu : Composite f s u) (hv : Composite f s v) : u = v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    cases hu with
    | nil =>
      cases hv with
      | nil => rfl
      | cons j hj => exact (Finset.notMem_empty j hj).elim
    | @cons _ i hi p hp =>
      cases hv with
      | nil => exact (Finset.notMem_empty i hi).elim
      | @cons _ j hj q hq =>
        by_cases e : i = j
        · subst j
          rw [ih _ (Finset.erase_ssubset hi) hp hq]
        obtain ⟨r,hr⟩ := flatten_exists f ((s.erase i).erase j)
        have ht : Composite f ((s.erase j).erase i)
            (eqToHom (congrArg D Finset.erase_right_comm) ≫ r) := by
          exact transportComposite f Finset.erase_right_comm hr
        rw [ih _ (Finset.erase_ssubset hi) hp (.cons j (Finset.mem_erase.mpr ⟨Ne.symm e,hj⟩) hr),
          ih _ (Finset.erase_ssubset hj) hq (.cons i (Finset.mem_erase.mpr ⟨e,hi⟩) ht),
          ← Category.assoc, square s i j hi hj e]
        simp only [Category.assoc]

end CatLib.ModularFunctor.Sewing
