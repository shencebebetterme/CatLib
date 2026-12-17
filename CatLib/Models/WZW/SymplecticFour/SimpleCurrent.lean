/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:36:22 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Boson

/-! # Tensoring by the full rectangle in `W(sp₆,4)`

A tensor invertible acts on the vector fusion graph by a permutation.
An automorphism fixing the empty diagram is trivial. Indeed, it preserves
the number of boxes (distance from the empty diagram), the degree, and
the sums of these invariants over all neighbors. These data distinguish
all thirty-five vertices. The rotated complement is thus the unique
automorphism taking the empty diagram to the full rectangle.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- Number of boxes in the diagram. -/
def boxes (i : Label) := i.val 0 + 2 * i.val 1 + 3 * i.val 2

private theorem remove : ∀ i : Label,
    i = empty ∨ ∃ j, Adj j i ∧ boxes i = boxes j + 1 := by decide +kernel

private theorem growth : ∀ i j : Label,
    Adj i j → boxes j ≤ boxes i + 1 := by decide +kernel

private theorem boxes_le (f : Label ≃ Label) (unit : f empty = empty)
    (graph : ∀ i j, Adj (f i) (f j) ↔ Adj i j) (i : Label) : boxes (f i) ≤ boxes i := by
  rcases remove i with rfl | ⟨j, h, e⟩
  · rw [unit]
  · have le := boxes_le f unit graph j
    exact (growth _ _ ((graph _ _).mpr h)).trans (by omega)
termination_by boxes i

private theorem sum_neighbors (f : Label ≃ Label)
    (graph : ∀ i j, Adj (f i) (f j) ↔ Adj i j)
    (g : Label → ℕ) (hg : ∀ i, g (f i) = g i) (i : Label) :
    ∑ j ∈ neighbors (f i), g j = ∑ j ∈ neighbors i, g j := by
  symm
  apply Finset.sum_bij (fun j _ => f j)
  · intro j hj
    simpa [neighbors, graph] using hj
  · exact fun _ _ _ _ e => f.injective e
  · intro j hj
    obtain ⟨b, rfl⟩ := f.surjective j
    exact ⟨b, by simpa [neighbors, graph] using hj, rfl⟩
  · exact fun j _ => (hg j).symm

private def mark (i : Label) := 100 * boxes i + (neighbors i).card

set_option maxHeartbeats 7000000 in
private theorem separate : ∀ i j : Label, mark i = mark j →
    ∑ k ∈ neighbors i, mark k = ∑ k ∈ neighbors j, mark k → i = j := by
  decide +kernel

/-- A graph automorphism fixing the vacuum fixes every vertex. -/
theorem graph_rigid (f : Label ≃ Label) (unit : f empty = empty)
    (graph : ∀ i j, Adj (f i) (f j) ↔ Adj i j) (i : Label) : f i = i := by
  have size (j : Label) : boxes (f j) = boxes j := by
    refine le_antisymm (boxes_le f unit graph j) ?_
    have g (a b) : Adj (f.symm a) (f.symm b) ↔ Adj a b := by
      simpa only [Equiv.apply_symm_apply] using (graph (f.symm a) (f.symm b)).symm
    simpa using boxes_le f.symm (f.symm_apply_eq.mpr unit.symm) g (f j)
  have m (j) : mark (f j) = mark j := by
    have card := sum_neighbors f graph (fun _ => 1) (fun _ => rfl) j
    simpa [mark, size] using congrArg (100 * boxes j + ·) card
  exact separate (f i) i (m i) (sum_neighbors f graph mark m i)

private def act : Label ≃ Label :=
  let := J_invertible.isEquivalence_tensorRight
  (labels.trans (SimpleClass.equivOfEquivalence (tensorRight J.rep).asEquivalence)).trans labels.symm

private def actIso (a : Label) : (labels (act a)).rep ≅ (labels a).rep ⊗ J.rep :=
  let := J_invertible.isEquivalence_tensorRight
  eqToIso (congrArg SimpleClass.rep (labels.apply_symm_apply _)) ≪≫
    SimpleClass.mapRepIso (tensorRight J.rep) (labels a)

private theorem act_graph (a b : Label) : Adj (act a) (act b) ↔ Adj a b := by
  let := J_invertible.isEquivalence_tensorRight
  let F := tensorRight J.rep
  let e := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := (labels b).rep)
    (Y := (labels vector).rep ⊗ (labels a).rep)) ⟨F.map_injective, F.map_surjective⟩
  have eq := e.finrank_eq.trans (Linear.homCongr ℂ (actIso b).symm
    ((α_ (labels vector).rep (labels a).rep J.rep) ≪≫
      whiskerLeftIso (labels vector).rep (actIso a).symm)).finrank_eq
  rw [vector_fusion, vector_fusion] at eq
  split_ifs at eq <;> simp_all

private theorem act_empty : act empty = rectangle := by
  let unit : (labels empty).rep ≅ 𝟙_ S :=
    (eqToIso (congrArg SimpleClass.rep labels_empty)) ≪≫ fusionUnitClassRepIso ℂ
  let e := actIso empty ≪≫ whiskerRightIso unit J.rep ≪≫ λ_ J.rep
  exact labels.injective (by simpa [J] using SimpleClass.of_eq_iff.mpr ⟨e⟩)

private theorem act_flip (a : Label) : act a = flip a := by
  let f : Label ≃ Label := act.trans ⟨flip, flip, flip_flip, flip_flip⟩
  have unit : f empty = empty := by
    change flip (act empty) = _
    rw [act_empty, ← flip_empty, flip_flip]
  have g (i j) : Adj (f i) (f j) ↔ Adj i j := (adj_flip _ _).trans (act_graph i j)
  have h : flip (act a) = a := graph_rigid f unit g a
  exact (flip_flip _).symm.trans (congrArg flip h)

/-- Tensoring on the left by the full rectangle rotates the complement. -/
theorem J_tensor (a : Label) : Nonempty (J.rep ⊗ (labels a).rep ≅ (labels (flip a)).rep) :=
  ⟨(β_ _ _) ≪≫ (actIso a).symm ≪≫ eqToIso (congrArg (fun i => (labels i).rep) (act_flip a))⟩

end CatLib.WZW.SymplecticFour
