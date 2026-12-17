/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:23:20 +08:00
-/
module

public import CatLib.RepresentationTheory.RectangularTableau
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! # Rows and columns of a Young tableau

For a permutation carrying a column of one tableau into distinct rows of
another, put each entry in its new row and its old column. Among sets with
prescribed row sizes the left-justified diagram uniquely minimizes the sum
of column numbers. This gives both the same-shape factorization and triangular
vanishing for different shapes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv YoungDiagram
variable {n : ℕ} {p q : Nat.Partition n}

/-- A numbering of the cells. Rows and columns start at zero. -/
abbrev Tableau (p : Nat.Partition n) := Fin n ≃ ↥(ofPartition p).cells

def tableau (p : Nat.Partition n) : Tableau p := Fintype.equivOfCardEq (by
  rw [Fintype.card_fin,Fintype.card_coe]
  exact (card_ofPartition p).symm)

namespace Tableau

variable (T : Tableau p) (U : Tableau q)

def cell (x : Fin n) := (T x).val

def row (x : Fin n) := (T.cell x).1

def col (x : Fin n) := (T.cell x).2

theorem cell_injective : Function.Injective T.cell := fun _ _ h => T.injective (Subtype.ext h)

theorem cells : Finset.univ.image T.cell = (ofPartition p).cells := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (T i).property
  · intro h
    obtain ⟨i,e⟩ := T.surjective ⟨x,h⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val e⟩

abbrev rows := RectangularTableau.preserving T.row

abbrev columns := RectangularTableau.preserving T.col

/-- Row and column permutations have trivial intersection. -/
theorem unique_product (c : T.columns) (r : T.rows) :
    c.val * r.val = 1 ↔ c = 1 ∧ r = 1 := by
  constructor
  · intro h
    have e : c.val = r.val⁻¹ := eq_inv_of_mul_eq_one_left h
    have h' : c.val ∈ T.rows := e ▸ T.rows.inv_mem r.property
    have i : c.val = 1 := Perm.ext fun x => T.cell_injective (Prod.ext (h' x) (c.property x))
    rw [i,one_mul] at h
    exact ⟨Subtype.ext i,Subtype.ext h⟩
  · rintro ⟨rfl,rfl⟩
    exact one_mul _

def intermediate (g : Perm (Fin n)) (x : Fin n) := (T.row (g x),U.col x)

def weight : ℤ := ∑ i, (T.col i : ℤ)

private def cost (D : YoungDiagram) (x : ℕ × ℕ) : ℤ :=
  2 * (x.2 : ℤ) + 1 - 2 * D.rowLen x.1

/-- The cost is negative exactly on the prescribed diagram and strictly
positive off it. -/
private theorem cost_minimum (D : YoungDiagram) (S : Finset (ℕ × ℕ))
    (h : (∑ x ∈ S, cost D x) ≤ ∑ x ∈ D.cells, cost D x) : S ⊆ D.cells := by
  have diff := sub_nonpos.mpr h
  rw [← Finset.sum_sdiff_sub_sum_sdiff] at diff
  have hn : (∑ x ∈ D.cells \ S, cost D x) ≤ 0 := by
    refine Finset.sum_nonpos fun ⟨i,j⟩ hx => ?_
    have ht := mem_iff_lt_rowLen.mp (show (i,j) ∈ D from (Finset.mem_sdiff.mp hx).1)
    simp only [cost]
    omega
  intro x hx
  by_contra ho
  have hp : 0 < ∑ y ∈ S \ D.cells, cost D y := by
    refine Finset.sum_pos (fun ⟨i,j⟩ hy => ?_) ⟨x,Finset.mem_sdiff.mpr ⟨hx,ho⟩⟩
    have ht : ¬ j < D.rowLen i := fun hi => (Finset.mem_sdiff.mp hy).2 (mem_iff_lt_rowLen.mpr hi)
    simp only [cost]
    omega
  exact hp.not_ge ((sub_nonpos.mp diff).trans hn)

theorem intermediate_mem (g : Perm (Fin n)) (h : Function.Injective (T.intermediate U g))
    (w : U.weight ≤ T.weight) (i : Fin n) : T.intermediate U g i ∈ (ofPartition p).cells := by
  refine cost_minimum (ofPartition p) (Finset.univ.image (T.intermediate U g)) ?_
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [Finset.sum_image h.injOn, ← T.cells, Finset.sum_image T.cell_injective.injOn]
  change (∑ x, (2 * (U.col x : ℤ) + 1 - 2 * (ofPartition p).rowLen (T.row (g x)))) ≤
    (∑ x, (2 * (T.col x : ℤ) + 1 - 2 * (ofPartition p).rowLen (T.row x)))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp g (fun x => ((ofPartition p).rowLen (T.row x) : ℤ))]
  unfold weight at w
  linarith

theorem permutation (g : Perm (Fin n)) (h : Function.Injective (T.intermediate U g))
    (w : U.weight ≤ T.weight) :
    ∃ c : Perm (Fin n), ∀ i, T.row (c i) = T.row (g i) ∧ T.col (c i) = U.col i := by
  let f := fun i => T.symm ⟨T.intermediate U g i,T.intermediate_mem U g h w i⟩
  have hf : Function.Injective f := fun _ _ e => h (congrArg Subtype.val (T.symm.injective e))
  refine ⟨Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨hf,rfl⟩), ?_⟩
  intro i
  have eq : T.cell (f i) = T.intermediate U g i := congrArg Subtype.val (T.apply_symm_apply _)
  exact Prod.mk.inj eq

theorem factor (g : Perm (Fin n)) (h : Function.Injective (T.intermediate T g)) :
    ∃ (r : T.rows) (c : T.columns), g = r.val * c.val := by
  obtain ⟨c,hc⟩ := T.permutation T g h le_rfl
  have hr : g * c⁻¹ ∈ T.rows := by
    intro x
    obtain ⟨y,rfl⟩ := c.surjective x
    change T.row (g (c.symm (c y))) = T.row (c y)
    rw [c.symm_apply_apply,(hc y).1]
  exact ⟨⟨_,hr⟩,⟨c,fun i => (hc i).2⟩,(inv_mul_cancel_right g c).symm⟩

end Tableau
end CatLib.Specht
