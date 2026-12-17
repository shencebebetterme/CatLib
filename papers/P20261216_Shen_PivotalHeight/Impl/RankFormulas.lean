/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:59:58 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Blocks

/-! # Rank computations for the Ising and cyclic branch tables -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {M : Witt.Model ℂ} {R : M.C} [MonObj R]

namespace Blocks
section Ising
variable {e : Fin 3 ≃ SimpleClass (LocalModules R)} (B : Blocks e)

/-- Three disjoint right branches and two summands in each left branch. -/
theorem direct_rank (x : ℕ)
    (left : ∀ i, Module.finrank ℂ (B.H i ⟶ B.H i) = 2)
    (sep : ∀ i j, i ≠ j → Module.finrank ℂ (branch e i ⟶ branch e j) = 0)
    (norm : ∀ i, Module.finrank ℂ (branch e i ⟶ branch e i) = x) :
    B.boundary.rank = 6 * x := by
  have r := weighted_rank B.prod B.lag B.H (branch e) B.dec (fun _ => 2) x
  have weight : ∀ i j, Module.finrank ℂ (branch e i ⟶ branch e j) ≠ 0 →
      Module.finrank ℂ (B.H i ⟶ B.H j) = 2 := by
    intro i j ne
    rw [show j = i from (not_ne_iff.mp (mt (sep i j) ne)).symm]
    exact left i
  have rows (i) : ∑ j, Module.finrank ℂ (branch e i ⟶ branch e j) = x := by
    rw [Finset.sum_eq_single i, norm]
    · exact fun j _ h => sep i j h.symm
    · simp
  exact (r weight rows).trans (by simp)

end Ising

/-- The vacuum and fermion have weight eight. Each odd branch has weight four. -/
def weight (i : Fin 4) : ℕ := if i = 0 ∨ i = 2 then 8 else 4

theorem sum_weight : ∑ i, weight i = 24 := by decide +kernel

section Cyclic
variable {e : Fin 4 ≃ SimpleClass (LocalModules R)} (B : Blocks e)

/-- The two odd twists coincide. They must be combined before squaring. -/
theorem cyclic_rank (x : ℕ)
    (left : ∀ i, Module.finrank ℂ (B.H i ⟶ B.H i) = weight i)
    (odd : B.H 1 ≅ B.H 3)
    (sep : ∀ i j, i ≠ j → (i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2) →
      Module.finrank ℂ (branch e i ⟶ branch e j) = 0)
    (rows : ∀ i, ∑ j, Module.finrank ℂ (branch e i ⟶ branch e j) = x) :
    B.boundary.rank = 24 * x := by
  rw [← sum_weight]
  refine weighted_rank B.prod B.lag B.H (branch e) B.dec weight x ?_ rows
  intro i j h
  by_cases eq : i = j
  · subst j
    exact left i
  have ne := mt (sep i j eq) h
  have pairs : (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by omega
  rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (Linear.homCongr ℂ (Iso.refl _) odd.symm).finrank_eq.trans (left 1)
  · exact (Linear.homCongr ℂ (Iso.refl _) odd).finrank_eq.trans (left 3)

end Cyclic

variable {I : Type} [Fintype I] {e : I ≃ SimpleClass (LocalModules R)} {B : Blocks e}

/-- Pass a count of invertible constituents and the orders of their squares
to the exact height and the whole set of pivots on the boundary. -/
theorem Lifts.height {Y : M.C} (h : B.Lifts Y) {n : ℕ}
    (count : {g : (Skeleton M.C)ˣ // Occurs g Y} ≃ Fin (2^n))
    (ord : ∀ g : {g : (Skeleton M.C)ˣ // Occurs g Y}, orderOf (g.val ^ 2) = 2^n) :
    B.boundary.height = n ∧ Nat.card (PivotalStructure B.boundary.C) = 2^n ∧
      ∀ p : PivotalStructure B.boundary.C, orderOf (pivotalSlopeAut ℂ p) = 2^n := by
  obtain ⟨E,orders⟩ := h
  let f := E.trans count
  have all (p : PivotalStructure B.boundary.C) : slopeOrder p = 2^n :=
    (orders p).trans (ord (E p))
  refine ⟨?_,(Nat.card_congr f).trans (Nat.card_fin _), fun p =>
    (orderOf_pivotalSlopeAut p).trans (all p)⟩
  have finite : B.boundary.height ≠ ⊤ := fun ht =>
    (pivotalHeight_eq_top_iff _).mp ht ⟨f.symm ⟨0,by positivity⟩⟩
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp finite
  obtain ⟨p,hp⟩ := (pivotalHeight_min_order B.boundary.C hm.symm).1
  have eq : m = n := (Nat.pow_right_injective (by decide : 1 < 2)) (hp.symm.trans (all p))
  exact hm.symm.trans (congrArg Nat.cast eq)

end Blocks

end CatLib.PivotalHeight
