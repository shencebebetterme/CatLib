/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:17:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteAlgebraProducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Adjacent crossings on the free columns of Lemma 2.1 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FreeColumn
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A U V : C} [MonObj A] [IsCommMonObj A]

theorem free_star_braiding_inv (v u : 𝟙_ C ⟶ U ⊗ A) :
    free (star v u) ≫ (β_ U U).inv ▷ A = free (star u v) := by
  rw [free, Category.assoc, extend_comp, star_braiding_inv, free]

theorem free_lastCrossing (f : 𝟙_ C ⟶ V ⊗ A) (v u : 𝟙_ C ⟶ U ⊗ A) :
    free (star (star f v) u) ≫ (lastCrossing U V).inv ▷ A =
      free (star (star f u) v) := by
  calc
    _ = free f ≫ V ◁ (free (star v u) ≫ (β_ U U).inv ▷ A) ≫
        (α_ V (U ⊗ U) A).inv ≫ (α_ V U U).inv ▷ A := by
      simp only [free_star, lastCrossing, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
      monoidal
    _ = _ := by
      rw [free_star_braiding_inv]
      simp only [free_star]
      monoidal

variable {ι : Type*}

/-- A crossing at depth `i` swaps precisely the two adjacent letters at that depth. -/
theorem free_products_crossing (u : ι → (𝟙_ C ⟶ U ⊗ A)) (n i : ℕ) (hi : i + 1 < n)
    (w : Fin n → ι) :
    free (products u n w) ≫ (crossing U (𝟙_ C) n i).inv ▷ A =
      free (products u n (w ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let s := Equiv.swap (0 : Fin (n + 2)) 1
        have ht : Fin.tail (Fin.tail (w ∘ s)) = Fin.tail (Fin.tail w) := by
          funext j
          change w (s j.succ.succ) = w j.succ.succ
          rw [show s j.succ.succ = j.succ.succ from
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
              change j.succ.succ ≠ (0 : Fin (n + 1)).succ
              exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))]
        change free (products u (n+2) w) ≫ (lastCrossing U _).inv ▷ A =
          free (products u (n+2) (w ∘ s))
        simp only [products, ht, free_lastCrossing]
        change free (star (star _ (u (w 0))) (u (w 1))) =
          free (star (star _ (u (w (s 1)))) (u (w (s 0))))
        simp [s]
    | succ i =>
      let a : Fin n := ⟨i, by omega⟩
      let b : Fin n := ⟨i+1, by omega⟩
      let s := Equiv.swap a.succ b.succ
      have ht : Fin.tail (w ∘ s) = Fin.tail w ∘ Equiv.swap a b := by
        funext j
        change w (s j.succ) = w ((Equiv.swap a b j).succ)
        by_cases ha : j = a
        · simp [ha, s]
        by_cases hb : j = b
        · simp [hb, s]
        rw [Equiv.swap_apply_of_ne_of_ne ha hb]
        rw [show s j.succ = j.succ from Equiv.swap_apply_of_ne_of_ne
          (by simpa using ha) (by simpa using hb)]
      have hz : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      change free (products u (n+1) w) ≫ (crossing U (𝟙_ C) n i).inv ▷ U ▷ A =
        free (products u (n+1) (w ∘ s))
      rw [products, products, ht, Function.comp_apply, hz, free_star, free_star,
        Category.assoc, Category.assoc, ← associator_inv_naturality_left,
        whisker_exchange_assoc, ← Category.assoc, ih i (by omega)]

end CatLib.Frobenius.FreeColumn
