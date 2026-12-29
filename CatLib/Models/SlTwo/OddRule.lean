/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:56:24 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenFusion
public import CatLib.FusionCategory.MugerRule
import Mathlib.Data.ZMod.Basic

/-! # Splitting the odd-level SU(2) rule

The two translates of the even labels by the top simple are the even
and odd weights respectively. They exhibit the full rule as the
product of the adjoint rule with the group ring of order two.
-/

@[expose] public section
namespace CatLib.SlTwo
open FusionTable
set_option maxHeartbeats 700000
variable {k : ℕ} (odd : k % 2 = 1)
local notation "G" => Multiplicative (ZMod 2)
local notation "g" => Multiplicative.ofAdd (1 : ZMod 2)

def oddWeight (k : ℕ) (a : Fin (k/2+1) × G) : Weight k :=
  if a.2 = 1 then evenWeight k a.1 else (evenWeight k a.1).rev

include odd

theorem oddWeight_bijective : Function.Bijective (oddWeight k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ e
    have f := congrArg Fin.val e
    have t : ∀ w : G, w = 1 ∨ w = g := by decide
    rcases t u with rfl|rfl <;> rcases t v with rfl|rfl <;>
      simp [oddWeight,evenWeight,show g ≠ (1:G) by decide,Fin.val_rev] at f ⊢ <;> omega
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,show Fintype.card G = 2 by decide]
  omega

/-- The top weight reflects one tensor label, hence flipping two labels
at once preserves every Clebsch–Gordan coefficient. -/
theorem odd_product_rule :
    Relabels (product (evenTable k) (ofMul G)) (table k) := by
  refine ⟨Equiv.ofBijective _ (oddWeight_bijective odd),?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨l,w⟩
  have t : ∀ x : G, x = 1 ∨ x = g := by decide
  have ne : g ≠ (1:G) := by decide
  have eq : g * g = (1:G) := by decide
  change evenTable k i j l * ofMul G u v w =
    table k (oddWeight k (i,u)) (oddWeight k (j,v)) (oddWeight k (l,w))
  rcases t u with rfl|rfl <;> rcases t v with rfl|rfl <;> rcases t w with rfl|rfl <;>
    simp [ofMul,oddWeight,ne,Ne.symm ne,eq,evenTable,FusionTable.restrict,
      table,fusion,evenWeight,Fin.val_rev,fusionCoeff,Nat.even_iff] <;> (try split_ifs) <;> omega

end CatLib.SlTwo
